// Browser-independent smoke test for the actual embedded script.
// Run: node audit/lab/smoke-test.mjs
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const html = readFileSync(new URL('./index.html', import.meta.url), 'utf8');
const nodes = new Map();
const attrs = s => Object.fromEntries([...s.matchAll(/([\w-]+)="([^"]*)"/g)].map(m => [m[1], m[2]]));
class Element {
  constructor(tag) {
    this.tag = tag;
    this.textContent = '';
    this.value = '';
    this.children = [];
    this.attributes = {};
    this.listeners = {};
  }
  setAttribute(k,v) { this.attributes[k] = v; }
  append(el) { this.children.push(el); }
  replaceChildren() { this.children = []; }
  addEventListener(event,fn) { this.listeners[event] = fn; }
}
for (const m of html.matchAll(/<([\w-]+)\b([^>]*\bid="[^"]+"[^>]*)>/g)) {
  const a = attrs(m[2]);
  assert.ok(!nodes.has(a.id), 'duplicate ID: ' + a.id);
  const el = new Element(m[1]);
  el.value = a.value || '';
  nodes.set(a.id,el);
}
const document = {
  getElementById(id) { assert.ok(nodes.has(id), 'unknown ID: ' + id); return nodes.get(id); },
  createElementNS(_ns,tag) { return new Element(tag); }
};
const code = html.match(/<script>([\s\S]*?)<\/script>/)[1];
vm.runInNewContext(code, {document}, {timeout: 20000});
const get = id => nodes.get(id).textContent;
const input = (id,value) => {
  const el = nodes.get(id);
  el.value = String(value);
  assert.equal(typeof el.listeners.input,'function');
  el.listeners.input();
};
assert.equal(get('count'),24);
assert.equal(get('threshold'),999);
assert.ok(Number(get('effective'))>0);
const speed = Number(get('speed')), energy = Number(get('energy'));
input('s',12);
assert.ok(Number(get('speed'))>speed);
assert.ok(Number(get('energy'))<energy);
input('j',12);
assert.equal(get('count'),48);
const selected = nodes.get('latticePlot').children.filter(x=>x.tag==='circle'&&x.attributes.fill==='#087b79');
assert.equal(selected.length,48);
input('p',2);
assert.equal(get('tail'),'não se aplica');
input('p',3);
input('N',5);
assert.ok(Number(get('tail'))>0&&Number(get('tail'))<.001);
input('stage',0);
assert.ok(Number(get('effective'))<0);
input('loss',0);
assert.equal(get('threshold'),0);
assert.ok(Number(get('effective'))>0);
console.log('Lab smoke test: initialization, sliders, chart generation and mathematical invariants passed.');
