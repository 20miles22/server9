// Douala BR online server (v5)
// Accounts + friends + parties + chat + voice signalling + solo/duo/squad matchmaking (bots fill the rest)
// + "Party Douala" hub + "Battle de Mboa" dance duels + kills leaderboard + payments (Flutterwave / dev mode).
// Run:  npm install && npm start     (uses the PORT variable of your host)
const http = require('http'), https = require('https'), fs = require('fs'), path = require('path'), crypto = require('crypto');
const { WebSocketServer } = require('ws');

const PORT = process.env.PORT || 8080, MAX = 50, WAIT_MS = +process.env.WAIT_MS || 20000;
const DATA = process.env.DATA_DIR || __dirname, F = n => path.join(DATA, n);
const SITE_URL = process.env.SITE_URL || '', PUBLIC_URL = process.env.PUBLIC_URL || '';
const FLW_SECRET = process.env.FLW_SECRET || '', FLW_HASH = process.env.FLW_HASH || '', DEV_PAY = process.env.DEV_PAYMENTS === '1';
const MBOA_FEE = 100;
const ADMIN_KEY = process.env.ADMIN_KEY || '';   // secret you choose; needed to grant items after a manual Mobile Money payment

// ---------- storage (json files; free hosts may wipe them on restart) ----------
const load = (n, d) => { try { return JSON.parse(fs.readFileSync(F(n), 'utf8')); } catch (e) { return d; } };
const store = { leaderboard: load('leaderboard.json', {}), users: load('users.json', {}), payments: load('payments.json', {}) };
const dirty = {}; const mark = k => dirty[k] = 1;
setInterval(() => { for (const k of Object.keys(dirty)) { try { fs.writeFileSync(F(k + '.json'), JSON.stringify(store[k])); } catch (e) {} delete dirty[k]; } }, 8000);
const lb = store.leaderboard, users = store.users, pays = store.payments;
const addLB = (name, f) => { const o = lb[name] || (lb[name] = { kills: 0, wins: 0 }); o[f]++; mark('leaderboard'); };

// ---------- accounts ----------
const sha = s => crypto.createHash('sha256').update(String(s)).digest('hex'), key = n => String(n || '').toLowerCase();
const validName = n => /^[A-Za-z0-9_]{3,16}$/.test(n || '');
function authUser(name, token) {
  if (!validName(name) || !token || String(token).length < 16) return null;
  const k = key(name); let u = users[k];
  if (!u) { u = users[k] = { name, th: sha(token), friends: [], reqIn: [], reqOut: [], ent: { pass: false, skins: [], credit: 0 }, created: Date.now() }; mark('users'); return u; }
  return u.th === sha(token) ? u : null;
}

// ---------- state ----------
const clients = new Map(), byName = new Map(), parties = new Map(), queues = { br1: null, br2: null, br4: null }, mboaQ = [];
let hub = null, nextId = 1;
const send = (c, o) => { try { if (c.ws.readyState === 1) c.ws.send(JSON.stringify(o)); } catch (e) {} };
const clean = (s, n) => String(s || '').replace(/[\u0000-\u001f<>&"'`]/g, '').slice(0, n);
const online = () => { for (const c of clients.values()) send(c, { t: 'online', n: clients.size }); };
const profile = c => ({ id: c.id, name: c.name, skin: c.skin, pick: c.pick });

function friendsPayload(u) {
  return {
    t: 'friends',
    friends: u.friends.map(k => { const c = byName.get(k), f = users[k]; return f ? { name: f.name, online: !!c, status: c ? (c.room ? 'match' : (c.party ? 'party' : 'lobby')) : 'offline' } : null; }).filter(Boolean),
    reqIn: u.reqIn.map(k => users[k] && users[k].name).filter(Boolean)
  };
}
const pushFriends = k => { const c = byName.get(k); if (c && users[k]) send(c, friendsPayload(users[k])); };
const presence = c => { if (c.key) for (const fk of users[c.key].friends) pushFriends(fk); };

// ---------- parties ----------
function partyPayload(p) { return { t: 'party', party: p ? { id: p.id, leaderId: p.leader, leader: (clients.get(p.leader) || {}).name, mode: p.mode, size: p.size, members: p.members.map(id => { const m = clients.get(id); return m ? profile(m) : null; }).filter(Boolean) } : null }; }
function partyBroadcast(p) { for (const id of p.members) { const m = clients.get(id); if (m) send(m, partyPayload(p)); } }
function leaveParty(c) {
  const p = c.party; if (!p) return; c.party = null; p.members = p.members.filter(i => i !== c.id);
  send(c, partyPayload(null)); presence(c);
  if (!p.members.length) { parties.delete(p.id); return; }
  if (p.leader === c.id) p.leader = p.members[0];
  partyBroadcast(p);
}
const sameGroup = (a, b) => (a.party && a.party === b.party) || (a.room && a.room === b.room);

// ---------- matchmaking ----------
function makeTeams(groups, size) {
  const teams = []; groups.sort((a, b) => b.length - a.length);
  for (const g of groups) { let t = teams.find(t => t.length + g.length <= size); if (!t) { t = []; teams.push(t); } t.push(...g); }
  return teams;
}
function startBR(q) {
  if (q.state !== 'waiting') return; q.state = 'playing'; clearTimeout(q.timer); clearInterval(q.tick); if (queues[q.key] === q) queues[q.key] = null;
  const clientsIn = q.groups.flat(); if (!clientsIn.length) return;
  const room = { mode: 'br', players: new Map(), host: clientsIn[0].id };
  const teams = makeTeams(q.groups.map(g => g.slice()), q.size), players = [];
  teams.forEach((t, ti) => t.forEach(c => { c.room = room; c.team = ti; room.players.set(c.id, c); players.push({ ...profile(c), team: ti }); }));
  const seed = (Math.random() * 1e9) | 0;
  for (const c of room.players.values()) send(c, { t: 'start', mode: 'br', size: q.size, seed, host: room.host, players, max: MAX });
}
function lobbyInfo(q) { const left = Math.max(0, Math.ceil((q.startAt - Date.now()) / 1000)), n = q.groups.flat().length; for (const c of q.groups.flat()) send(c, { t: 'lobby', n, max: MAX, in: left }); }
function queueBR(group, size) {
  const k = 'br' + size; let q = queues[k];
  if (!q) { q = queues[k] = { key: k, size, groups: [], state: 'waiting', startAt: Date.now() + WAIT_MS }; q.timer = setTimeout(() => startBR(q), WAIT_MS); q.tick = setInterval(() => lobbyInfo(q), 1000); }
  group.forEach(c => c.queue = q); q.groups.push(group); lobbyInfo(q);
  if (q.groups.flat().length >= MAX) startBR(q);
}
function joinHub(c) {
  if (!hub) { hub = { mode: 'party', players: new Map(), host: null, seed: (Math.random() * 1e9) | 0 }; }
  const existing = [...hub.players.values()].map(profile);
  hub.players.set(c.id, c); c.room = hub; c.team = null; if (!hub.host) hub.host = c.id;
  send(c, { t: 'start', mode: 'party', seed: hub.seed, host: hub.host, players: existing.concat(profile(c)), max: MAX });
  for (const o of hub.players.values()) if (o !== c) send(o, { t: 'joined', p: profile(c) });
}
function tryMboa() {
  while (mboaQ.length >= 2) {
    const a = mboaQ.shift(), b = mboaQ.shift(), room = { mode: 'mboa', players: new Map([[a.id, a], [b.id, b]]), host: a.id };
    a.room = b.room = room; a.queue = b.queue = null; a.team = 0; b.team = 1;
    const seed = (Math.random() * 1e9) | 0, players = [profile(a), profile(b)];
    for (const c of [a, b]) send(c, { t: 'start', mode: 'mboa', seed, host: a.id, players, fee: MBOA_FEE, max: 2 });
  }
}
function leaveRoom(c) {
  const room = c.room; if (room) {
    c.room = null; room.players.delete(c.id);
    if (!room.players.size) { if (room === hub) hub = null; }
    else {
      for (const p of room.players.values()) send(p, { t: 'left', id: c.id });
      if (room.host === c.id) { room.host = room.players.keys().next().value; for (const p of room.players.values()) send(p, { t: 'host', id: room.host }); }
    }
  }
  unqueue(c); presence(c);
}
function unqueue(c) {
  const q = c.queue; if (q) { q.groups = q.groups.filter(g => !g.includes(c)); for (const g of q.groups) for (const m of g) if (m.queue === q) {} ; if (!q.groups.length && q.state === 'waiting') { clearTimeout(q.timer); clearInterval(q.tick); if (queues[q.key] === q) queues[q.key] = null; } c.queue = null; }
  const i = mboaQ.indexOf(c); if (i >= 0) mboaQ.splice(i, 1);
}

// ---------- payments ----------
const CATALOG = {
  pack_1: { fcfa: 500, credit: 1000 }, pack_2: { fcfa: 1200, credit: 3000 }, pack_3: { fcfa: 3000, credit: 8000 },
  pass: { fcfa: 2500, pass: true }, adskip: { fcfa: 500, adskip: true }, skin_22: { fcfa: 1500, skin: 22 }, skin_23: { fcfa: 2000, skin: 23 }, skin_24: { fcfa: 2500, skin: 24 }, skin_25: { fcfa: 3500, skin: 25 }
};
function fulfill(ref) {
  const p = pays[ref]; if (!p || p.status === 'paid') return; p.status = 'paid'; p.paid = Date.now();
  const u = users[key(p.name)], it = CATALOG[p.item]; if (!u || !it) return;
  if (it.credit) u.ent.credit += it.credit; if (it.pass) u.ent.pass = true; if (it.adskip) u.ent.adskip = true; if (it.skin && !u.ent.skins.includes(it.skin)) u.ent.skins.push(it.skin);
  mark('payments'); mark('users'); const c = byName.get(key(p.name)); if (c) send(c, { t: 'ent', ent: u.ent });
}
function flw(method, url, body) {
  return new Promise((res, rej) => {
    const r = https.request(url, { method, headers: { Authorization: 'Bearer ' + FLW_SECRET, 'Content-Type': 'application/json' } }, rs => { let d = ''; rs.on('data', x => d += x); rs.on('end', () => { try { res(JSON.parse(d)); } catch (e) { rej(e); } }); });
    r.on('error', rej); if (body) r.write(JSON.stringify(body)); r.end();
  });
}
async function verifyRef(ref) {
  const p = pays[ref]; if (!p || p.status === 'paid' || !FLW_SECRET) return;
  try { const r = await flw('GET', 'https://api.flutterwave.com/v3/transactions/verify_by_reference?tx_ref=' + encodeURIComponent(ref)); const d = r && r.data;
    if (r.status === 'success' && d && d.status === 'successful' && d.currency === 'XAF' && +d.amount >= p.fcfa) fulfill(ref); } catch (e) {}
}
const body = req => new Promise(res => { let d = ''; req.on('data', x => { d += x; if (d.length > 10000) req.destroy(); }); req.on('end', () => { try { res(JSON.parse(d || '{}')); } catch (e) { res({}); } }); });
const json = (res, code, o) => { res.writeHead(code, { 'Content-Type': 'application/json', 'Access-Control-Allow-Origin': '*', 'Access-Control-Allow-Headers': 'Content-Type' }); res.end(JSON.stringify(o)); };

const server = http.createServer(async (req, res) => {
  const url = new URL(req.url, 'http://x');
  if (req.method === 'OPTIONS') return json(res, 204, {});
  if (url.pathname === '/leaderboard') return json(res, 200, Object.entries(lb).map(([name, v]) => ({ name, kills: v.kills, wins: v.wins })).sort((a, b) => b.kills - a.kills).slice(0, 20));
  if (url.pathname === '/pay/create' && req.method === 'POST') {
    const b = await body(req), u = authUser(b.name, b.token), it = CATALOG[b.item];
    if (!u || !it) return json(res, 400, { error: 'bad request' });
    const ref = 'DBR-' + crypto.randomBytes(6).toString('hex'); pays[ref] = { name: u.name, item: b.item, fcfa: it.fcfa, status: 'pending', created: Date.now() }; mark('payments');
    if (DEV_PAY) return json(res, 200, { ref, link: PUBLIC_URL + '/pay/dev?ref=' + ref });
    if (!FLW_SECRET) return json(res, 503, { error: 'payments-not-configured' });
    try {
      const r = await flw('POST', 'https://api.flutterwave.com/v3/payments', { tx_ref: ref, amount: it.fcfa, currency: 'XAF', redirect_url: SITE_URL + '?paid=' + ref, customer: { email: u.name + '@douala-br.game', name: u.name }, customizations: { title: 'Douala BR' } });
      if (r && r.data && r.data.link) return json(res, 200, { ref, link: r.data.link });
      return json(res, 502, { error: 'provider' });
    } catch (e) { return json(res, 502, { error: 'provider' }); }
  }
  if (url.pathname === '/pay/webhook' && req.method === 'POST') {
    const b = await body(req); if (!FLW_HASH || req.headers['verif-hash'] !== FLW_HASH) return json(res, 401, {});
    const ref = b && b.data && b.data.tx_ref; if (ref) await verifyRef(ref); return json(res, 200, {});
  }
  if (url.pathname === '/pay/status') { const ref = url.searchParams.get('ref'), p = pays[ref]; if (!p) return json(res, 404, {}); await verifyRef(ref); return json(res, 200, { status: pays[ref].status }); }
  // after a manual Mobile Money payment you confirm, grant the item:  /admin/grant?key=ADMIN_KEY&name=player&item=adskip
  if (url.pathname === '/admin/grant') {
    if (!ADMIN_KEY || url.searchParams.get('key') !== ADMIN_KEY) return json(res, 403, { error: 'forbidden' });
    const u = users[key(url.searchParams.get('name'))], item = url.searchParams.get('item');
    if (!u || !CATALOG[item]) return json(res, 404, { error: 'unknown player or item' });
    const ref = 'ADM-' + crypto.randomBytes(5).toString('hex'); pays[ref] = { name: u.name, item, fcfa: CATALOG[item].fcfa, status: 'pending', created: Date.now() };
    fulfill(ref); return json(res, 200, { ok: true, granted: item, to: u.name });
  }
  if (url.pathname === '/pay/dev' && DEV_PAY) { fulfill(url.searchParams.get('ref')); res.writeHead(200, { 'Content-Type': 'text/html' }); return res.end('Payment OK (dev). You can close this page.'); }
  res.writeHead(200, { 'Access-Control-Allow-Origin': '*' }); res.end('Douala BR server is running. Players online: ' + clients.size);
});
const wss = new WebSocketServer({ server, maxPayload: 20000 });

wss.on('connection', ws => {
  const c = { ws, id: 'p' + (nextId++), name: 'Player', key: null, skin: 0, pick: 0, room: null, party: null, queue: null, team: null, lastChat: 0 };
  clients.set(c.id, c);
  ws.on('message', async raw => {
    const now = Date.now(); c.rate = (c.rate || 0) + 1; if (now - (c.rateT || 0) > 1000) { c.rate = 1; c.rateT = now; } if (c.rate > 60) return;   // anti-spam: 60 messages per second
    let m; try { m = JSON.parse(raw); } catch (e) { return; }
    const u = c.key ? users[c.key] : null;
    switch (m.t) {
      case 'hello': send(c, { t: 'hi', id: c.id, online: clients.size, now: Date.now() }); online(); break;
      case 'auth': {
        const a = authUser(m.name, m.token); if (!a) { send(c, { t: 'autherr' }); break; }
        const old = byName.get(key(a.name)); if (old && old !== c) { try { old.ws.close(); } catch (e) {} }
        c.name = a.name; c.key = key(a.name); byName.set(c.key, c); c.skin = m.skin | 0; c.pick = m.pick | 0;
        send(c, { t: 'authok', name: a.name, ent: a.ent }); send(c, friendsPayload(a)); presence(c); break;
      }
      case 'prof': c.skin = m.skin | 0; c.pick = m.pick | 0; if (!c.key && m.name) c.name = clean(m.name, 16) || c.name; if (c.party) partyBroadcast(c.party); break;
      case 'fsearch': {
        const q = key(clean(m.q, 16)); if (!q || !u) break;
        const list = Object.keys(users).filter(k => k.startsWith(q) && k !== c.key).slice(0, 8).map(k => ({ name: users[k].name, friend: u.friends.includes(k), sent: u.reqOut.includes(k) }));
        send(c, { t: 'fres', list }); break;
      }
      case 'fadd': {
        const tk = key(m.to), v = users[tk]; if (!u || !v || tk === c.key || u.friends.includes(tk)) break;
        if (u.reqIn.includes(tk)) { u.reqIn = u.reqIn.filter(x => x !== tk); v.reqOut = v.reqOut.filter(x => x !== c.key); u.friends.push(tk); v.friends.push(c.key); }
        else if (!u.reqOut.includes(tk)) { u.reqOut.push(tk); v.reqIn.push(c.key); }
        mark('users'); pushFriends(c.key); pushFriends(tk); break;
      }
      case 'facc': case 'fdec': {
        const tk = key(m.from), v = users[tk]; if (!u || !v || !u.reqIn.includes(tk)) break;
        u.reqIn = u.reqIn.filter(x => x !== tk); v.reqOut = v.reqOut.filter(x => x !== c.key);
        if (m.t === 'facc') { u.friends.push(tk); v.friends.push(c.key); }
        mark('users'); pushFriends(c.key); pushFriends(tk); break;
      }
      case 'frem': { const tk = key(m.name), v = users[tk]; if (!u || !v) break; u.friends = u.friends.filter(x => x !== tk); v.friends = v.friends.filter(x => x !== c.key); mark('users'); pushFriends(c.key); pushFriends(tk); break; }
      case 'pinv': {
        const tk = key(m.to), t = byName.get(tk); if (!u || !t || !u.friends.includes(tk) || t.party === c.party && c.party) break;
        if (!c.party) { const p = { id: 'q' + (nextId++), leader: c.id, members: [c.id], mode: m.mode || 'br', size: m.size | 0 || 1 }; parties.set(p.id, p); c.party = p; partyBroadcast(p); }
        if (c.party.members.length < 4) send(t, { t: 'pinv', from: c.name, pid: c.party.id }); break;
      }
      case 'pacc': {
        const p = parties.get(m.pid); if (!p || p.members.length >= 4 || c.queue || c.room) break; leaveParty(c);
        p.members.push(c.id); c.party = p; partyBroadcast(p); presence(c); break;
      }
      case 'pleave': leaveParty(c); break;
      case 'pset': { const p = c.party; if (p && p.leader === c.id) { if (['br', 'party', 'mboa'].includes(m.mode)) p.mode = m.mode; if ([1, 2, 4].includes(m.size)) p.size = m.size; partyBroadcast(p); } break; }
      case 'chat': {
        const now = Date.now(); if (now - c.lastChat < 700) break; c.lastChat = now;
        const text = clean(m.text, 120).trim(); if (!text) break; const out = { t: 'chat', ch: m.ch, from: c.name, text };
        if (m.ch === 'party' && c.party) c.party.members.forEach(i => send(clients.get(i), out));
        else if (m.ch === 'team' && c.room) { for (const o of c.room.players.values()) if (o.team === c.team) send(o, out); }
        else if (m.ch === 'all') for (const o of clients.values()) if (!o.room || o.room.mode === 'party') send(o, { ...out, ch: 'all' });
        break;
      }
      case 'sig': { const t = clients.get(m.to); if (t && sameGroup(c, t) && m.d) send(t, { t: 'sig', from: c.id, d: m.d }); break; }
      case 'voice': { for (const o of clients.values()) if (o !== c && sameGroup(c, o)) send(o, { t: 'voice', id: c.id, on: !!m.on }); break; }
      case 'queue': {
        if (c.room || c.queue) break; const mode = m.mode, size = [1, 2, 4].includes(m.size) ? m.size : 1;
        let group = [c]; if (c.party) { if (c.party.leader !== c.id) break; group = c.party.members.map(i => clients.get(i)).filter(Boolean); if (group.some(g => g.room || g.queue)) break; }
        if (mode === 'br') queueBR(group, Math.max(size, group.length > 2 ? 4 : group.length > 1 ? 2 : 1));
        else if (mode === 'party') group.forEach(joinHub);
        else if (mode === 'mboa') { group.forEach(g => { g.queue = { key: 'mboa', groups: [], state: 'waiting' }; mboaQ.push(g); }); tryMboa(); send(c, { t: 'lobby', n: mboaQ.length, max: 2, in: 0 }); }
        break;
      }
      case 'startnow': if (c.queue && c.queue.key.startsWith('br')) startBR(c.queue); break;
      case 'leaveq': case 'leave': leaveRoom(c); break;
      case 'win': if (c.room && c.room.mode === 'br' && !c.room.won) { c.room.won = true; addLB(c.name, 'wins'); } break;
      case 'claim': if (u && u.ent.credit > 0) { const n = u.ent.credit; u.ent.credit = 0; mark('users'); send(c, { t: 'claimed', n }); send(c, { t: 'ent', ent: u.ent }); } break;
      case 'ent': if (u) send(c, { t: 'ent', ent: u.ent }); break;
      case 'r': {
        const room = c.room; if (!room || !m.m) break;
        if (m.m.t === 's' && Array.isArray(m.m.a)) {       // anti-cheat: a player cannot run faster than the game allows on the ground
          const a = m.m.a, onGround = ((a[4] >> 2) & 3) === 0, t = Date.now();
          if (onGround && c.lp && c.lg) { const dt = Math.max(.001, (t - c.lt) / 1000), d = Math.hypot(a[0] - c.lp[0], a[2] - c.lp[2]);
            if (d / dt > 30 && d > 4) { c.strikes = (c.strikes || 0) + 1; if (c.strikes >= 8) { try { ws.close(); } catch (e) {} } break; } }
          c.lp = [a[0], a[1], a[2]]; c.lt = t; c.lg = onGround;
        }
        if (m.m.t === 'die' && m.m.by && m.m.by !== m.m.id && room.mode !== 'mboa') { const k = room.players.get(m.m.by); room.kc = room.kc || {}; if (k && room.mode === 'br' && (room.kc[k.id] = (room.kc[k.id] || 0) + 1) <= 80) addLB(k.name, 'kills'); }
        const out = { t: 'r', from: c.id, m: m.m };
        if (m.to) { const p = room.players.get(m.to); if (p) send(p, out); } else for (const p of room.players.values()) if (p !== c) send(p, out);
        break;
      }
    }
  });
  ws.on('close', () => { leaveRoom(c); leaveParty(c); clients.delete(c.id); if (c.key && byName.get(c.key) === c) { byName.delete(c.key); presence(c); } online(); });
  ws.on('error', () => {});
});
server.listen(PORT, () => console.log('Douala BR server on port ' + PORT + (DEV_PAY ? ' (DEV payments)' : '') + (FLW_SECRET ? ' (Flutterwave on)' : '')));
