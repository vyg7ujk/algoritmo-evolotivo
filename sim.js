(() => {
"use strict";
// ============================================================================
// ECOSSISTEMA ADAPTATIVO v1.2 (HIDROLOGIA, CLIMA & EIXO TEMPORAL)
// ============================================================================

const canvas = document.getElementById("world"), ctx = canvas.getContext("2d");
const popChart = document.getElementById("popChart"), pcx = popChart.getContext("2d");
const sciChart = document.getElementById("sciChart"), scx = sciChart.getContext("2d");

const W = 960, H = 600;
const EDGE_MARGIN = 78;
const INITIAL_PREY = 44;
const MAX_PREY = 92;
const MIN_SAFE_PREY = 14;
const MAX_PLANTS = 175;
const INITIAL_PLANTS = 115;
const PREDATOR_INITIAL = 6;
const PREDATOR_MIN = 3;
const PREDATOR_MAX = 16;
const GENERATION_TICKS = 1000;
const CHART_SAMPLE_INTERVAL = 125;

const KEYS = [
  "camouflage",
  "speed",
  "longevity",
  "metabolism",
  "perception",
  "sociability",
  "plasticity",
  "ornament"
];

const LABELS = {
  camouflage: "Camuflagem",
  speed: "Velocidade",
  longevity: "Longevidade",
  metabolism: "Metabolismo",
  perception: "Percepção",
  sociability: "Sociabilidade",
  plasticity: "Aprendizagem",
  ornament: "Ornamento Sex."
};

const SPECIES_PALETTE = [
  "#4ade80", "#38bdf8", "#c084fc", "#f472b6", "#fb923c", "#2dd4bf", "#a78bfa", "#60a5fa", "#facc15", "#fb7185"
];

const INPUTS = 18, HIDDEN = 10, OUTPUTS = 5;
const BASE_MUTATION = 0.065;
const clamp = (x, a, b) => Math.max(a, Math.min(b, x));
const rand = (a, b) => a + Math.random() * (b - a);
const dist = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
const $ = id => document.getElementById(id);

let population = [], plants = [], predators = [], nutrients = [], waterBodies = [];
let waterReserve = 72;
let netWaterFlux = 0;
let generation = 1, tick = 0, totalTicks = 0;
let births = 0, deaths = 0, kills = 0;
let starvationDeaths = 0, predationDeaths = 0, ageDeaths = 0;
let sexualSelections = 0, driftEvents = 0;
let avgEnergyGain = 0, avgEnergySpent = 0;
let popHistory = [], sciHistory = [], fullTelemetry = [], bestArchive = [];
let running = false, raf = 0, speed = 6, logs = [];
let nextSpeciesId = 1, knownSpecies = new Set();
let selectedAgent = null;

let activeEvent = { type: null, label: "Ambiente Estável", remaining: 0 };

const SEASONS = [
  { name: "Primavera", desc: "Chuvas moderadas & floração", growth: 1.4, cost: 0.92, rain: 0.045, evap: 0.028, tint: "rgba(52, 211, 153, 0.04)" },
  { name: "Verão", desc: "Calor intenso & alta evaporação", growth: 1.12, cost: 1.03, rain: 0.022, evap: 0.052, tint: "rgba(250, 204, 21, 0.04)" },
  { name: "Outono", desc: "Chuvas suaves & dispersão", growth: 0.92, cost: 0.97, rain: 0.038, evap: 0.030, tint: "rgba(251, 146, 60, 0.04)" },
  { name: "Inverno", desc: "Frio seco & baixa evaporação", growth: 0.62, cost: 1.14, rain: 0.018, evap: 0.016, tint: "rgba(56, 189, 248, 0.06)" }
];

const biomes = [
  { name: "Floresta", x: 0, y: 0, w: W / 3, h: H, color: "#163830", moisture: 1.35, camouflage: 1.0, cost: 0.95 },
  { name: "Campos", x: W / 3, y: 0, w: W / 3, h: H, color: "#324027", moisture: 1.05, camouflage: 0.72, cost: 1.0 },
  { name: "Deserto", x: 2 * W / 3, y: 0, w: W / 3, h: H, color: "#4d3f28", moisture: 0.70, camouflage: 0.48, cost: 1.12 }
];

function currentSeason() {
  const idx = Math.floor((tick / GENERATION_TICKS) * 4) % 4;
  return SEASONS[idx];
}

function log(msg, type = "") {
  logs.unshift({ msg, type });
  logs = logs.slice(0, 10);
  $("log").innerHTML = logs.map(x => `<div class="log-entry ${x.type}">${x.msg}</div>`).join("");
}

function biomeAt(x, y) {
  return biomes.find(b => x >= b.x && x < b.x + b.w) || biomes[1];
}

function currentMutationRate() {
  return activeEvent.type === "mutation" && activeEvent.remaining > 0 ? BASE_MUTATION * 2.8 : BASE_MUTATION;
}

function randGenes() {
  const g = {};
  for (const k of KEYS) g[k] = [rand(12, 88), rand(12, 88)];
  g.dominance = rand(0.6, 1.0);
  g.neutralLoci = [rand(0, 1), rand(0, 1), rand(0, 1), rand(0, 1)];
  g.epigeneticMark = 0;
  return g;
}

function express(g, k) {
  const a = g[k][0], b = g[k][1];
  const hi = Math.max(a, b), lo = Math.min(a, b);
  let val = hi * g.dominance + lo * (1 - g.dominance);
  const epi = g.epigeneticMark || 0;
  if (k === "metabolism") val = clamp(val - epi * 10, 0, 100);
  if (k === "perception" && epi < 0) val = clamp(val + Math.abs(epi) * 8, 0, 100);
  return val;
}

function phenotype(g) {
  const t = {};
  for (const k of KEYS) t[k] = express(g, k);
  return t;
}

function geneticDistance(g1, g2) {
  let sum = 0;
  for (const k of KEYS) {
    const m1 = (g1[k][0] + g1[k][1]) / 2;
    const m2 = (g2[k][0] + g2[k][1]) / 2;
    sum += Math.abs(m1 - m2) / 100;
  }
  return sum / KEYS.length;
}

function neutralDivergence(g1, g2) {
  if (!g1.neutralLoci || !g2.neutralLoci) return 0;
  let sum = 0;
  for (let i = 0; i < 4; i++) {
    sum += Math.abs(g1.neutralLoci[i] - g2.neutralLoci[i]);
  }
  return sum / 4;
}

function randBrain(isPredator = false) {
  const w1 = Array.from({ length: HIDDEN }, () => Array.from({ length: INPUTS }, () => rand(-0.7, 0.7)));
  const b1 = Array.from({ length: HIDDEN }, () => rand(-0.25, 0.25));
  const w2 = Array.from({ length: OUTPUTS }, () => Array.from({ length: HIDDEN }, () => rand(-0.7, 0.7)));
  const b2 = Array.from({ length: OUTPUTS }, () => rand(-0.2, 0.2));

  w1[0][1] = 1.2;  w2[1][0] = 1.1;  w2[0][0] = -1.1;
  w1[1][2] = 1.2;  w2[3][1] = 1.1;  w2[2][1] = -1.1;
  if (!isPredator) {
    w1[2][4] = -1.3; w2[1][2] = 1.2; w2[0][2] = -1.2;
    w1[3][5] = -1.3; w2[3][3] = 1.2; w2[2][3] = -1.2;
  }
  return { w1, b1, w2, b2 };
}

function cloneBrain(b) {
  return {
    w1: b.w1.map(r => r.slice()),
    b1: b.b1.slice(),
    w2: b.w2.map(r => r.slice()),
    b2: b.b2.slice()
  };
}

function cloneGenes(g) {
  const out = {
    dominance: g.dominance,
    neutralLoci: g.neutralLoci ? g.neutralLoci.slice() : [0, 0, 0, 0],
    epigeneticMark: g.epigeneticMark || 0
  };
  for (const k of KEYS) out[k] = g[k].slice();
  return out;
}

function sampleInterior(min, max) {
  const u = (Math.random() + Math.random()) / 2;
  return min + u * (max - min);
}

function makePlant(
  x = sampleInterior(EDGE_MARGIN + 22, W - EDGE_MARGIN - 22),
  y = sampleInterior(EDGE_MARGIN + 22, H - EDGE_MARGIN - 22),
  maturity = rand(0.45, 1.0)
) {
  const b = biomeAt(x, y);
  return {
    x: clamp(x, EDGE_MARGIN + 18, W - EDGE_MARGIN - 18),
    y: clamp(y, EDGE_MARGIN + 18, H - EDGE_MARGIN - 18),
    maturity,
    seedCooldown: rand(90, 240),
    moisture: b.moisture,
    alive: true
  };
}

function dropNutrient(x, y, richness = 1.0) {
  if (nutrients.length > 65) nutrients.shift();
  nutrients.push({
    x: clamp(x, EDGE_MARGIN + 20, W - EDGE_MARGIN - 20),
    y: clamp(y, EDGE_MARGIN + 20, H - EDGE_MARGIN - 20),
    timer: 140,
    richness
  });
}

function initWaterBodies() {
  waterBodies = [
    { x: W * 0.20, y: H * 0.34, baseR: 34, r: 34, label: "Lago da Floresta" },
    { x: W * 0.50, y: H * 0.64, baseR: 29, r: 29, label: "Lagoa dos Campos" },
    { x: W * 0.78, y: H * 0.38, baseR: 21, r: 21, label: "Oásis do Deserto" }
  ];
}

function stepWater(season) {
  let rain = season.rain;
  let evap = season.evap;

  if (activeEvent.type === "rain" && activeEvent.remaining > 0) {
    rain += 0.14;
    evap *= 0.4;
  } else if (activeEvent.type === "drought" && activeEvent.remaining > 0) {
    rain *= 0.1;
    evap += 0.09;
  }

  const weatherNoise = Math.sin(totalTicks * 0.012) * 0.012;
  netWaterFlux = (rain + weatherNoise) - evap;
  waterReserve = clamp(waterReserve + netWaterFlux, 8, 100);

  const scale = 0.45 + (waterReserve / 100) * 0.75;
  for (const wb of waterBodies) {
    wb.r = wb.baseR * scale;
  }
}

function stepNutrients() {
  for (let i = nutrients.length - 1; i >= 0; i--) {
    const n = nutrients[i];
    n.timer--;
    if (n.timer <= 0) {
      if (plants.length < MAX_PLANTS) {
        plants.push(makePlant(n.x + rand(-14, 14), n.y + rand(-14, 14), 0.35));
      }
      nutrients.splice(i, 1);
    }
  }
}

function stepPlants(season) {
  const waterFactor = 0.45 + (waterReserve / 100) * 0.85;
  let growthMult = season.growth * waterFactor;
  if (activeEvent.type === "drought" && activeEvent.remaining > 0) growthMult *= 0.35;
  if (activeEvent.type === "rain" && activeEvent.remaining > 0) growthMult *= 1.45;
  if (activeEvent.type === "bloom" && activeEvent.remaining > 0) growthMult *= 2.0;

  const newSeeds = [];
  for (const pl of plants) {
    if (!pl.alive) continue;
    if (pl.maturity < 1.0) {
      pl.maturity = Math.min(1.0, pl.maturity + 0.003 * pl.moisture * growthMult);
    } else {
      pl.seedCooldown -= pl.moisture * growthMult;
      if (pl.seedCooldown <= 0 && plants.length + newSeeds.length < MAX_PLANTS) {
        pl.seedCooldown = rand(170, 350);
        const ang = rand(0, Math.PI * 2);
        const rad = rand(22, 68);
        const sx = pl.x + Math.cos(ang) * rad;
        const sy = pl.y + Math.sin(ang) * rad;
        if (sx > EDGE_MARGIN + 20 && sx < W - EDGE_MARGIN - 20 && sy > EDGE_MARGIN + 20 && sy < H - EDGE_MARGIN - 20) {
          newSeeds.push(makePlant(sx, sy, 0.25));
        }
      }
    }
  }
  if (newSeeds.length) plants.push(...newSeeds);

  const minPlants = activeEvent.type === "drought" ? 42 : (season.name === "Inverno" ? 64 : 85);
  while (plants.length < minPlants) {
    plants.push(makePlant(undefined, undefined, 0.45));
  }
}

function makeAgent(
  genome = randGenes(),
  baseBrain = randBrain(false),
  x = sampleInterior(EDGE_MARGIN + 45, W - EDGE_MARGIN - 45),
  y = sampleInterior(EDGE_MARGIN + 45, H - EDGE_MARGIN - 45),
  speciesId = null
) {
  const sp = speciesId || nextSpeciesId++;
  knownSpecies.add(sp);
  return {
    id: Math.random().toString(36).slice(2, 7).toUpperCase(),
    kind: "prey",
    speciesId: sp,
    x,
    y,
    prevX: x,
    prevY: y,
    genome,
    t: phenotype(genome),
    baseBrain,
    liveBrain: cloneBrain(baseBrain),
    lastHidden: new Array(HIDDEN).fill(0),
    lastAction: 0,
    memFoodX: 0,
    memFoodY: 0,
    memFoodStr: 0,
    memDangerX: 0,
    memDangerY: 0,
    memDangerStr: 0,
    energy: rand(75, 95),
    hydration: rand(78, 98),
    age: 0,
    food: 0,
    children: 0,
    denseReward: 0,
    coopCount: 0,
    learnedGain: 0,
    stressAccum: 0,
    alive: true,
    cooldown: rand(0, 25),
    prevFoodDist: null,
    stallTicks: 0,
    alliesNearby: 0
  };
}

function makePredator(
  genome = randGenes(),
  baseBrain = randBrain(true),
  x = sampleInterior(EDGE_MARGIN + 55, W - EDGE_MARGIN - 55),
  y = sampleInterior(EDGE_MARGIN + 55, H - EDGE_MARGIN - 55),
  initialEnergy = 105
) {
  return {
    id: "P-" + Math.random().toString(36).slice(2, 6).toUpperCase(),
    kind: "predator",
    x,
    y,
    vx: rand(-1.2, 1.2),
    vy: rand(-1.2, 1.2),
    genome,
    t: phenotype(genome),
    baseBrain,
    liveBrain: cloneBrain(baseBrain),
    lastHidden: new Array(HIDDEN).fill(0),
    lastAction: 0,
    age: 0,
    energy: initialEnergy,
    hydration: 92,
    alive: true,
    kills: 0,
    cooldown: 40
  };
}

function nearest(list, a, filterFn = null) {
  let best = null, d = Infinity;
  for (const o of list) {
    if (o === a || o.alive === false) continue;
    if (filterFn && !filterFn(o)) continue;
    const n = dist(a, o);
    if (n < d) { d = n; best = o; }
  }
  return best ? { item: best, d } : null;
}

function eligible(a) {
  return a.alive && a.age >= 50 && a.cooldown <= 0 && a.energy >= 52;
}

function mixGenes(a, b) {
  const mutRate = currentMutationRate();
  const allelicProb = activeEvent.type === "mutation" ? 0.30 : 0.13;
  const g = {};
  for (const k of KEYS) {
    g[k] = [
      Math.random() < 0.5 ? a.genome[k][0] : a.genome[k][1],
      Math.random() < 0.5 ? b.genome[k][0] : b.genome[k][1]
    ];
    for (let i = 0; i < 2; i++) {
      if (Math.random() < allelicProb) {
        g[k][i] = clamp(g[k][i] + rand(-18, 18), 0, 100);
      }
    }
  }
  g.dominance = clamp((a.genome.dominance + b.genome.dominance) / 2 + rand(-0.06, 0.06), 0.55, 1.0);

  g.neutralLoci = [0, 1, 2, 3].map(idx => {
    const base = Math.random() < 0.5
      ? (a.genome.neutralLoci ? a.genome.neutralLoci[idx] : rand(0, 1))
      : (b.genome.neutralLoci ? b.genome.neutralLoci[idx] : rand(0, 1));
    return clamp(base + rand(-0.045, 0.045) * (mutRate / BASE_MUTATION), 0, 1);
  });

  const parentEpi = ((a.genome.epigeneticMark || 0) + (b.genome.epigeneticMark || 0)) * 0.25;
  const envStress = ((a.stressAccum || 0) + (b.stressAccum || 0)) / 2;
  const inducedMark = envStress > 0.45 ? -0.65 : (a.energy > 95 ? 0.55 : 0);
  g.epigeneticMark = clamp(parentEpi + inducedMark * 0.5, -1, 1);

  return g;
}

function crossoverBrain(a, b) {
  const mutRate = currentMutationRate();
  const out = cloneBrain(a);
  for (const key of ["w1", "b1", "w2", "b2"]) {
    if (Array.isArray(out[key][0])) {
      for (let i = 0; i < out[key].length; i++) {
        for (let j = 0; j < out[key][i].length; j++) {
          if (Math.random() < 0.5) out[key][i][j] = b[key][i][j];
          if (Math.random() < mutRate) out[key][i][j] += rand(-0.28, 0.28);
        }
      }
    } else {
      for (let i = 0; i < out[key].length; i++) {
        if (Math.random() < 0.5) out[key][i] = b[key][i];
        if (Math.random() < mutRate) out[key][i] += rand(-0.24, 0.24);
      }
    }
  }
  return out;
}

function applyLifetimeLearning(agent, rewardSignal) {
  if (Math.abs(rewardSignal) < 0.001) return;
  const lr = (agent.t.plasticity / 100) * 0.018;
  const action = agent.lastAction;
  const delta = clamp(rewardSignal, -1, 1) * lr;
  if (delta > 0) agent.learnedGain += delta;
  for (let j = 0; j < HIDDEN; j++) {
    agent.liveBrain.w2[action][j] = clamp(
      agent.liveBrain.w2[action][j] + delta * agent.lastHidden[j],
      -3.0,
      3.0
    );
  }
}

function spawnChild(a, b, isAsexual = false) {
  const childGenome = mixGenes(a, b);
  let childSpecies = a.speciesId;
  if (geneticDistance(childGenome, a.genome) > 0.155) {
    childSpecies = nextSpeciesId++;
    if (!knownSpecies.has(childSpecies)) {
      knownSpecies.add(childSpecies);
      log(`Especiação! Nova linhagem evolutiva (Espécie #${childSpecies}) surgiu.`, "spec");
    }
  }

  const childBrain = crossoverBrain(a.baseBrain, b.baseBrain);
  const child = makeAgent(
    childGenome,
    childBrain,
    clamp((a.x + b.x) / 2 + rand(-18, 18), EDGE_MARGIN + 22, W - EDGE_MARGIN - 22),
    clamp((a.y + b.y) / 2 + rand(-18, 18), EDGE_MARGIN + 22, H - EDGE_MARGIN - 22),
    childSpecies
  );
  child.energy = 65;
  population.push(child);

  if (isAsexual) {
    a.energy -= 32;
    a.cooldown = 125;
    a.children++;
  } else {
    a.energy -= 16;
    b.energy -= 16;
    a.cooldown = 105;
    b.cooldown = 105;
    a.children++;
    b.children++;
  }
  births++;
  log(
    isAsexual
      ? "Reprodução clonal (partenogênese): linhagem multiplicou-se por abundância."
      : "Seleção Sexual: parceiros compatíveis transmitiram alelos e marcas epigenéticas.",
    "birth"
  );
  return true;
}

function reproduce(a, b) {
  const aliveCount = population.filter(o => o.alive).length;
  if (aliveCount >= MAX_PREY) return false;
  if (!eligible(a) || !eligible(b)) return false;

  const gDist = geneticDistance(a.genome, b.genome);
  if (gDist > 0.65) return false;

  const ornamentAppeal = (b.t.ornament / 100) * 0.45;
  const vigorAppeal = clamp(b.energy / 130, 0, 1) * 0.35;
  const assortativeBonus = (1 - gDist) * 0.35;
  const acceptProb = clamp(0.25 + ornamentAppeal + vigorAppeal + assortativeBonus, 0.2, 0.98);

  if (Math.random() > acceptProb) return false;

  sexualSelections++;
  return spawnChild(a, b, false);
}

function neuralForward(agent, input) {
  const brain = agent.liveBrain;
  const hidden = brain.w1.map((row, i) =>
    Math.tanh(row.reduce((s, w, j) => s + w * input[j], brain.b1[i]))
  );
  agent.lastHidden = hidden;
  const out = brain.w2.map((row, i) =>
    row.reduce((s, w, j) => s + w * hidden[j], brain.b2[i])
  );
  let best = 0;
  for (let i = 1; i < out.length; i++) {
    if (out[i] > out[best]) best = i;
  }
  agent.lastAction = best;
  return best;
}

function edgePushVector(x, y) {
  const buffer = EDGE_MARGIN + 28;
  let px = 0, py = 0;
  if (x < buffer) px = (buffer - x) / buffer;
  else if (x > W - buffer) px = -((x - (W - buffer)) / buffer);

  if (y < buffer) py = (buffer - y) / buffer;
  else if (y > H - buffer) py = -((y - (H - buffer)) / buffer);

  return { px, py, intensity: Math.max(Math.abs(px), Math.abs(py)) };
}

function inputsFor(a) {
  const visionRange = 165 + (a.t.perception / 100) * 210;
  const f = nearest(plants, a, pl => pl.maturity >= 0.2 && dist(a, pl) <= visionRange);
  const p = nearest(predators, a, pr => dist(a, pr) <= visionRange * 1.15);
  const ally = nearest(population, a, o => o.speciesId === a.speciesId && dist(a, o) <= 145);
  const ep = edgePushVector(a.x, a.y);

  let fx = 0, fy = 0;
  if (f && f.d > 0.001) {
    fx = (f.item.x - a.x) / f.d;
    fy = (f.item.y - a.y) / f.d;
  }

  let px = 0, py = 0;
  if (p && p.d > 0.001) {
    px = (p.item.x - a.x) / p.d;
    py = (p.item.y - a.y) / p.d;
    a.memDangerX = -px;
    a.memDangerY = -py;
    a.memDangerStr = 1.0;
    a.stressAccum = clamp(a.stressAccum + 0.015, 0, 1);
  }

  let ax = 0, ay = 0;
  if (ally && ally.d > 0.001) {
    ax = (ally.item.x - a.x) / ally.d;
    ay = (ally.item.y - a.y) / ally.d;
  }

  return [
    1,
    fx,
    fy,
    f ? clamp(1 - f.d / visionRange, 0, 1) : 0,
    px,
    py,
    p ? clamp(1 - p.d / (visionRange * 1.15), 0, 1) : 0,
    ax * (a.t.sociability / 100),
    ay * (a.t.sociability / 100),
    a.memFoodX * a.memFoodStr,
    a.memFoodY * a.memFoodStr,
    a.memDangerX * a.memDangerStr,
    a.memDangerY * a.memDangerStr,
    a.energy / 120,
    ep.px,
    ep.py,
    a.t.perception / 100,
    a.t.sociability / 100
  ];
}

function moveAgent(a) {
  a.prevX = a.x;
  a.prevY = a.y;
  const action = neuralForward(a, inputsFor(a));
  const v = 0.85 + (a.t.speed / 100) * 1.85;
  const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1], [0, 0]];
  const ep = edgePushVector(a.x, a.y);

  let dx = dirs[action][0] * v + ep.px * v * 1.35;
  let dy = dirs[action][1] * v + ep.py * v * 1.35;

  if (Math.hypot(dx, dy) < 0.25) {
    const toCenterX = (W / 2 - a.x) / (W / 2);
    const toCenterY = (H / 2 - a.y) / (H / 2);
    dx += toCenterX * 0.65 + rand(-0.4, 0.4);
    dy += toCenterY * 0.65 + rand(-0.4, 0.4);
  }

  a.x += dx;
  a.y += dy;

  const minX = EDGE_MARGIN + 4, maxX = W - EDGE_MARGIN - 4;
  const minY = EDGE_MARGIN + 4, maxY = H - EDGE_MARGIN - 4;
  if (a.x < minX) a.x = minX + (minX - a.x) * 0.6;
  else if (a.x > maxX) a.x = maxX - (a.x - maxX) * 0.6;
  if (a.y < minY) a.y = minY + (minY - a.y) * 0.6;
  else if (a.y > maxY) a.y = maxY - (a.y - maxY) * 0.6;

  a.memFoodStr *= 0.985;
  a.memDangerStr *= 0.98;
}

function updateDenseRewardAndCoop(a, nearPlant, aliveList) {
  const ep = edgePushVector(a.x, a.y);
  let stepReward = 0;
  let extraEnergyCost = 0;

  if (nearPlant) {
    if (a.prevFoodDist !== null) {
      const delta = a.prevFoodDist - nearPlant.d;
      stepReward += clamp(delta * 0.035, -0.05, 0.12);
    }
    a.prevFoodDist = nearPlant.d;
  } else {
    a.prevFoodDist = null;
  }

  let allies = 0;
  for (const other of aliveList) {
    if (other !== a && other.speciesId === a.speciesId && dist(a, other) < 60) {
      allies++;
      if (other.memFoodStr > a.memFoodStr + 0.15) {
        a.memFoodX = other.memFoodX;
        a.memFoodY = other.memFoodY;
        a.memFoodStr = other.memFoodStr * 0.85;
      }
    }
  }
  a.alliesNearby = allies;
  if (allies > 0 && a.t.sociability > 45) {
    const coopBonus = Math.min(3, allies) * (a.t.sociability / 100) * 0.015;
    stepReward += coopBonus;
    a.coopCount += 0.025;
  }

  if (ep.intensity === 0) {
    stepReward += 0.008;
  } else {
    stepReward -= ep.intensity * 0.12;
  }

  const stepDist = Math.hypot(a.x - a.prevX, a.y - a.prevY);
  if (stepDist < 0.25) {
    a.stallTicks++;
    if (a.stallTicks > 14) {
      stepReward -= 0.035;
      a.energy -= 0.03;
      extraEnergyCost += 0.03;
    }
  } else {
    a.stallTicks = 0;
  }

  const normReward = Math.tanh(stepReward * 4) * 0.08;
  a.denseReward += normReward;
  applyLifetimeLearning(a, normReward);
  return extraEnergyCost;
}

function computeScore(a) {
  return Math.max(0, a.age * 0.015 + a.food * 6.0 + a.children * 15.0 + a.coopCount * 1.2 + a.denseReward);
}

function kill(a, why) {
  if (!a.alive) return;
  a.alive = false;
  deaths++;
  dropNutrient(a.x, a.y, 1.0);
  if (why === "predação") {
    kills++;
    predationDeaths++;
  } else if (why === "fome") {
    starvationDeaths++;
  } else {
    ageDeaths++;
  }
  log("Seleção natural: organismo eliminado por " + why + " (nutrientes reciclados).", "death");
}

function predatorStep(p, aliveCount) {
  if (!p.alive) return;
  p.age++;
  if (p.cooldown > 0) p.cooldown--;

  const target = nearest(population, p);
  const stealthBuffer = aliveCount <= 16 ? 0.45 : (aliveCount <= 26 ? 0.85 : 1.15);
  const detectRange = (135 + (p.t.perception / 100) * 140) * stealthBuffer;
  const speedVal = 1.18 + (p.t.speed / 100) * 1.3;

  const ep = edgePushVector(p.x, p.y);
  let tx = 0, ty = 0;
  if (target) {
    const b = biomeAt(target.item.x, target.item.y);
    const cam = (target.item.t.camouflage / 100) * b.camouflage;
    const ornamentExposure = (target.item.t.ornament / 100) * 0.22;
    const groupShield = Math.min(0.20, target.item.alliesNearby * 0.05);
    const effRange = detectRange * (1 - cam * 0.38 + ornamentExposure - groupShield);
    if (target.d <= effRange && target.d > 0.001) {
      tx = (target.item.x - p.x) / target.d;
      ty = (target.item.y - p.y) / target.d;
    }
  }

  const predInput = [
    1, tx, ty, target ? clamp(1 - target.d / 280, 0, 1) : 0,
    ep.px, ep.py, p.energy / 140, p.t.speed / 100,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ];
  const act = neuralForward(p, predInput);
  const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1], [0, 0]];
  if (tx !== 0 || ty !== 0) {
    p.vx = tx * speedVal * 0.85 + dirs[act][0] * speedVal * 0.22;
    p.vy = ty * speedVal * 0.85 + dirs[act][1] * speedVal * 0.22;
  } else {
    p.vx = clamp(p.vx + dirs[act][0] * 0.32 + ep.px * 0.65 + rand(-0.22, 0.22), -speedVal, speedVal);
    p.vy = clamp(p.vy + dirs[act][1] * 0.32 + ep.py * 0.65 + rand(-0.22, 0.22), -speedVal, speedVal);
  }

  p.x += p.vx;
  p.y += p.vy;

  const minX = EDGE_MARGIN + 6, maxX = W - EDGE_MARGIN - 6;
  const minY = EDGE_MARGIN + 6, maxY = H - EDGE_MARGIN - 6;
  if (p.x < minX) { p.x = minX; p.vx = Math.abs(p.vx); }
  else if (p.x > maxX) { p.x = maxX; p.vx = -Math.abs(p.vx); }
  if (p.y < minY) { p.y = minY; p.vy = Math.abs(p.vy); }
  else if (p.y > maxY) { p.y = maxY; p.vy = -Math.abs(p.vy); }

  const metEff = 0.65 + (100 - p.t.metabolism) / 145;
  p.energy -= 0.085 * metEff + (p.t.speed / 100) * 0.03;
  p.hydration = clamp(p.hydration - 0.024, 0, 100);
  for (const wb of waterBodies) {
    if (dist(p, wb) <= wb.r + 14) {
      p.hydration = Math.min(100, p.hydration + 1.5);
    }
  }
  if (p.hydration < 20) {
    p.energy -= 0.04;
  }

  if (target && target.d < 14 && target.item.alive && aliveCount > 12) {
    kill(target.item, "predação");
    p.energy = Math.min(145, p.energy + 52);
    p.hydration = Math.min(100, p.hydration + 22);
    p.kills++;
    applyLifetimeLearning(p, 0.85);

    const activePreds = predators.filter(x => x.alive).length;
    if (p.energy > 110 && p.cooldown <= 0 && aliveCount > 24 && activePreds < PREDATOR_MAX) {
      p.energy -= 48;
      p.cooldown = 85;
      const matePred = nearest(predators, p);
      const childG = matePred ? mixGenes(p, matePred.item) : mixGenes(p, p);
      const childB = matePred ? crossoverBrain(p.baseBrain, matePred.item.baseBrain) : crossoverBrain(p.baseBrain, p.baseBrain);
      predators.push(
        makePredator(
          childG,
          childB,
          clamp(p.x + rand(-22, 22), EDGE_MARGIN + 15, W - EDGE_MARGIN - 15),
          clamp(p.y + rand(-22, 22), EDGE_MARGIN + 15, H - EDGE_MARGIN - 15),
          78
        )
      );
      log(`Coevolução: predador adaptado reproduziu-se (${activePreds + 1} ativos).`, "evo");
    }
  }

  const maxPredAge = 950 + p.t.longevity * 8.0;
  if (p.energy <= 0 || p.age > maxPredAge) {
    p.alive = false;
    dropNutrient(p.x, p.y, 1.4);
  }
}

function computeGeneticDiversity(aliveList) {
  if (aliveList.length < 2) return 0;
  let total = 0, pairs = 0;
  const step = Math.max(1, Math.floor(aliveList.length / 22));
  for (let i = 0; i < aliveList.length; i += step) {
    for (let j = i + step; j < aliveList.length; j += step) {
      total += geneticDistance(aliveList[i].genome, aliveList[j].genome);
      pairs++;
    }
  }
  return pairs ? Math.round((total / pairs) * 100) : 0;
}

function computeNeutralClock(aliveList) {
  if (aliveList.length < 2) return 0;
  let total = 0, pairs = 0;
  const step = Math.max(1, Math.floor(aliveList.length / 20));
  for (let i = 0; i < aliveList.length; i += step) {
    for (let j = i + step; j < aliveList.length; j += step) {
      total += neutralDivergence(aliveList[i].genome, aliveList[j].genome);
      pairs++;
    }
  }
  return pairs ? total / pairs : 0;
}

function computeShannonIndex(aliveList) {
  if (aliveList.length === 0) return 0;
  const counts = {};
  for (const a of aliveList) {
    counts[a.speciesId] = (counts[a.speciesId] || 0) + 1;
  }
  let h = 0;
  const n = aliveList.length;
  for (const sp in counts) {
    const p = counts[sp] / n;
    if (p > 0) h -= p * Math.log(p);
  }
  return h;
}

function recordChartSample() {
  const alivePrey = population.filter(o => o.alive);
  const alivePreds = predators.filter(p => p.alive);
  const activeSpecies = new Set(alivePrey.map(o => o.speciesId)).size;
  const diversity = computeGeneticDiversity(alivePrey);
  const neutralClock = computeNeutralClock(alivePrey);
  const shannon = computeShannonIndex(alivePrey);

  const timeLabel = `G${generation}·${(totalTicks / 1000).toFixed(1)}k`;
  popHistory.push({
    prey: alivePrey.length,
    preds: alivePreds.length,
    water: Math.round(waterReserve),
    totalTicks,
    generation,
    timeLabel
  });
  if (popHistory.length > 85) popHistory.shift();

  sciHistory.push({
    diversity,
    species: activeSpecies,
    neutral: Math.round(neutralClock * 100),
    totalTicks,
    generation,
    timeLabel
  });
  if (sciHistory.length > 85) sciHistory.shift();

  fullTelemetry.push({
    totalTicks,
    generation,
    prey: alivePrey.length,
    preds: alivePreds.length,
    species: activeSpecies,
    plants: plants.length,
    waterReserve: waterReserve.toFixed(1),
    diversity,
    neutralClock: neutralClock.toFixed(4),
    shannon: shannon.toFixed(4)
  });
}

function advanceGeneration() {
  const sorted = [...population].sort((a, b) => computeScore(b) - computeScore(a));
  if (sorted.length > 0) {
    bestArchive = sorted.slice(0, 8).map(o => ({
      genome: cloneGenes(o.genome),
      baseBrain: cloneBrain(o.baseBrain),
      speciesId: o.speciesId
    }));
  }

  const alivePrey = population.filter(o => o.alive);
  const activeSpecies = new Set(alivePrey.map(o => o.speciesId)).size;

  population = alivePrey;

  if (population.length < MIN_SAFE_PREY) {
    driftEvents++;
    log(`Deriva Genética (Efeito Fundador): gargalo populacional alterou frequências alélicas.`, "evo");
  }

  while (population.length < MIN_SAFE_PREY) {
    if (bestArchive.length >= 2 && Math.random() < 0.65) {
      const p1 = bestArchive[Math.floor(Math.random() * bestArchive.length)];
      const p2 = bestArchive[Math.floor(Math.random() * bestArchive.length)];
      const child = makeAgent(
        mixGenes(p1, p2),
        crossoverBrain(p1.baseBrain, p2.baseBrain),
        sampleInterior(EDGE_MARGIN + 40, W - EDGE_MARGIN - 40),
        sampleInterior(EDGE_MARGIN + 40, H - EDGE_MARGIN - 40),
        p1.speciesId
      );
      child.energy = 80;
      population.push(child);
    } else {
      const migrant = makeAgent(randGenes(), randBrain(false));
      migrant.energy = 82;
      population.push(migrant);
    }
  }

  generation++;
  tick = 0;
  births = 0;
  deaths = 0;
  kills = 0;
  sexualSelections = 0;
  log(`Geração ${generation} · ${population.length} presas · ${activeSpecies} espécies em evolução.`, "gen");
}

function step() {
  tick++;
  totalTicks++;

  if (activeEvent.remaining > 0) {
    activeEvent.remaining--;
    if (activeEvent.remaining === 0) {
      activeEvent = { type: null, label: "Ambiente Estável", remaining: 0 };
    }
  }

  const season = currentSeason();
  stepWater(season);
  stepNutrients();
  stepPlants(season);

  let aliveList = population.filter(o => o.alive);

  if (aliveList.length < 12) {
    driftEvents++;
    const useArchive = bestArchive.length > 0 && Math.random() < 0.5;
    const parent = useArchive ? bestArchive[Math.floor(Math.random() * bestArchive.length)] : null;
    const immigrant = parent
      ? makeAgent(
          mixGenes(parent, parent),
          crossoverBrain(parent.baseBrain, parent.baseBrain),
          sampleInterior(EDGE_MARGIN + 45, W - EDGE_MARGIN - 45),
          sampleInterior(EDGE_MARGIN + 45, H - EDGE_MARGIN - 45),
          parent.speciesId
        )
      : makeAgent(randGenes(), randBrain(false));
    immigrant.energy = 80;
    population.push(immigrant);
    aliveList = population.filter(o => o.alive);
  }

  const densityPenalty = aliveList.length > 65 ? (aliveList.length - 65) * 0.0035 : 0;
  let cycleGainTotal = 0;
  let cycleSpentTotal = 0;

  for (const a of aliveList) {
    a.age++;
    if (a.cooldown > 0) a.cooldown--;
    if (a.energy < 35) a.stressAccum = clamp(a.stressAccum + 0.006, 0, 1);
    else a.stressAccum = clamp(a.stressAccum - 0.002, 0, 1);

    moveAgent(a);

    const b = biomeAt(a.x, a.y);
    const metEfficiency = 0.55 + (100 - a.t.metabolism) / 140;
    const speedCost = (a.t.speed / 100) * 0.032;
    const ornamentCost = (a.t.ornament / 100) * 0.015;
    const baseCost = (0.042 * metEfficiency + speedCost + ornamentCost + densityPenalty) * b.cost * season.cost;
    a.energy -= baseCost;
    cycleSpentTotal += baseCost;

    const thirstLoss = (0.022 + (a.t.speed / 100) * 0.015) * b.cost * (season.name === "Verão" ? 1.3 : 1.0);
    a.hydration = clamp(a.hydration - thirstLoss, 0, 100);
    for (const wb of waterBodies) {
      if (dist(a, wb) <= wb.r + 12) {
        a.hydration = Math.min(100, a.hydration + 1.4);
        applyLifetimeLearning(a, 0.15);
      }
    }
    if (a.hydration < 25) {
      const dehydCost = (25 - a.hydration) * 0.0025;
      a.energy -= dehydCost;
      cycleSpentTotal += dehydCost;
      a.stressAccum = clamp(a.stressAccum + 0.008, 0, 1);
    }

    const nearPlant = nearest(plants, a, pl => pl.maturity >= 0.2);
    cycleSpentTotal += updateDenseRewardAndCoop(a, nearPlant, aliveList);

    if (nearPlant && nearPlant.d < 15) {
      const idx = plants.indexOf(nearPlant.item);
      if (idx !== -1) {
        const gain = 22 + nearPlant.item.maturity * 26;
        a.memFoodX = clamp((nearPlant.item.x - a.prevX) / 20, -1, 1);
        a.memFoodY = clamp((nearPlant.item.y - a.prevY) / 20, -1, 1);
        a.memFoodStr = 1.0;

        plants.splice(idx, 1);
        const prevEnergy = a.energy;
        a.energy = Math.min(140, a.energy + gain);
        a.hydration = Math.min(100, a.hydration + 6 + nearPlant.item.moisture * 6);
        cycleGainTotal += (a.energy - prevEnergy);
        a.food++;
        a.prevFoodDist = null;
        applyLifetimeLearning(a, 0.65);
      }
    }

    const currentCount = population.filter(o => o.alive).length;
    if (eligible(a) && currentCount < MAX_PREY) {
      const mate = nearest(population, a, o => o !== a && eligible(o));
      if (mate && mate.d < 48) {
        if (reproduce(a, mate.item)) {
          cycleSpentTotal += 32;
          applyLifetimeLearning(a, 0.9);
        }
      } else if (a.energy >= 92 && currentCount < 65) {
        if (spawnChild(a, a, true)) {
          cycleSpentTotal += 32;
          applyLifetimeLearning(a, 0.85);
        }
      }
    }

    const maxAge = 720 + a.t.longevity * 10.5;
    if (a.energy <= 0) {
      kill(a, "fome");
    } else if (a.age > maxAge) {
      kill(a, "envelhecimento");
    }
  }

  if (aliveList.length > 0) {
    const instGain = cycleGainTotal / aliveList.length;
    const instSpent = cycleSpentTotal / aliveList.length;
    avgEnergyGain = avgEnergyGain * 0.92 + instGain * 0.08;
    avgEnergySpent = avgEnergySpent * 0.92 + instSpent * 0.08;
  }

  const currentAlive = population.filter(o => o.alive).length;
  for (const p of predators) {
    predatorStep(p, currentAlive);
  }
  predators = predators.filter(p => p.alive);
  while (predators.length < PREDATOR_MIN) {
    predators.push(makePredator());
  }

  if (totalTicks % CHART_SAMPLE_INTERVAL === 0) {
    recordChartSample();
  }

  if (tick >= GENERATION_TICKS) {
    advanceGeneration();
  }
}

function speciesColor(spId) {
  return SPECIES_PALETTE[(spId - 1) % SPECIES_PALETTE.length];
}

function drawWorld() {
  ctx.clearRect(0, 0, W, H);
  const season = currentSeason();

  for (const b of biomes) {
    ctx.fillStyle = b.color;
    ctx.fillRect(b.x, b.y, b.w, b.h);
  }

  ctx.fillStyle = season.tint;
  ctx.fillRect(0, 0, W, H);

  if (activeEvent.type === "drought") {
    ctx.fillStyle = "rgba(217, 119, 6, 0.12)";
    ctx.fillRect(0, 0, W, H);
  } else if (activeEvent.type === "mutation") {
    ctx.fillStyle = "rgba(168, 85, 247, 0.10)";
    ctx.fillRect(0, 0, W, H);
  }

  ctx.fillStyle = "rgba(15, 23, 42, 0.36)";
  ctx.fillRect(0, 0, W, EDGE_MARGIN);
  ctx.fillRect(0, H - EDGE_MARGIN, W, EDGE_MARGIN);
  ctx.fillRect(0, EDGE_MARGIN, EDGE_MARGIN, H - 2 * EDGE_MARGIN);
  ctx.fillRect(W - EDGE_MARGIN, EDGE_MARGIN, EDGE_MARGIN, H - 2 * EDGE_MARGIN);

  ctx.strokeStyle = "rgba(255,255,255,0.04)";
  ctx.lineWidth = 1;
  for (let x = 0; x <= W; x += 40) {
    ctx.beginPath(); ctx.moveTo(x, 0); ctx.lineTo(x, H); ctx.stroke();
  }
  for (let y = 0; y <= H; y += 40) {
    ctx.beginPath(); ctx.moveTo(0, y); ctx.lineTo(W, y); ctx.stroke();
  }

  ctx.strokeStyle = "rgba(248, 113, 113, 0.25)";
  ctx.lineWidth = 1.5;
  ctx.strokeRect(EDGE_MARGIN, EDGE_MARGIN, W - 2 * EDGE_MARGIN, H - 2 * EDGE_MARGIN);

  for (const wb of waterBodies) {
    const grad = ctx.createRadialGradient(wb.x, wb.y, wb.r * 0.15, wb.x, wb.y, wb.r);
    grad.addColorStop(0, "rgba(56, 189, 248, 0.52)");
    grad.addColorStop(0.75, "rgba(14, 165, 233, 0.28)");
    grad.addColorStop(1, "rgba(14, 165, 233, 0.04)");
    ctx.fillStyle = grad;
    ctx.beginPath();
    ctx.arc(wb.x, wb.y, wb.r, 0, Math.PI * 2);
    ctx.fill();

    ctx.strokeStyle = "rgba(125, 211, 252, 0.35)";
    ctx.lineWidth = 1.2;
    ctx.beginPath();
    ctx.arc(wb.x, wb.y, wb.r * 0.88, 0, Math.PI * 2);
    ctx.stroke();
  }

  if (activeEvent.type === "rain" && activeEvent.remaining > 0) {
    ctx.strokeStyle = "rgba(125, 211, 252, 0.25)";
    ctx.lineWidth = 1;
    for (let i = 0; i < 45; i++) {
      const rx = ((totalTicks * 17 + i * 97) % W);
      const ry = ((totalTicks * 29 + i * 53) % H);
      ctx.beginPath();
      ctx.moveTo(rx, ry);
      ctx.lineTo(rx - 4, ry + 10);
      ctx.stroke();
    }
  }

  for (const n of nutrients) {
    ctx.fillStyle = "rgba(56, 189, 248, 0.55)";
    ctx.beginPath();
    ctx.arc(n.x, n.y, 2.2, 0, Math.PI * 2);
    ctx.fill();
  }

  for (const pl of plants) {
    ctx.fillStyle = pl.maturity > 0.7 ? "#facc15" : "#a3e635";
    const radius = 1.8 + pl.maturity * 2.1;
    ctx.beginPath();
    ctx.arc(pl.x, pl.y, radius, 0, Math.PI * 2);
    ctx.fill();
  }

  const alivePrey = population.filter(o => o.alive);
  ctx.strokeStyle = "rgba(74, 222, 128, 0.14)";
  ctx.lineWidth = 1;
  for (let i = 0; i < alivePrey.length; i++) {
    const a = alivePrey[i];
    if (a.t.sociability <= 50) continue;
    for (let j = i + 1; j < alivePrey.length; j++) {
      const b = alivePrey[j];
      if (a.speciesId === b.speciesId && dist(a, b) < 55) {
        ctx.beginPath();
        ctx.moveTo(a.x, a.y);
        ctx.lineTo(b.x, b.y);
        ctx.stroke();
      }
    }
  }

  for (const a of alivePrey) {
    ctx.fillStyle = speciesColor(a.speciesId);
    ctx.beginPath();
    ctx.arc(a.x, a.y, 4.6, 0, Math.PI * 2);
    ctx.fill();

    if (a.t.ornament > 58) {
      ctx.strokeStyle = "rgba(244, 114, 182, 0.75)";
      ctx.lineWidth = 1.2;
      ctx.beginPath();
      ctx.arc(a.x, a.y, 6.4, 0, Math.PI * 2);
      ctx.stroke();
    }

    if (selectedAgent === a) {
      ctx.strokeStyle = "#38bdf8";
      ctx.lineWidth = 2;
      ctx.beginPath();
      ctx.arc(a.x, a.y, 10, 0, Math.PI * 2);
      ctx.stroke();
    }
  }

  for (const p of predators) {
    if (!p.alive) continue;
    ctx.fillStyle = "rgba(248, 113, 113, 0.08)";
    ctx.beginPath();
    ctx.arc(p.x, p.y, 75 + (p.t.perception / 100) * 75, 0, Math.PI * 2);
    ctx.fill();

    ctx.fillStyle = "#f87171";
    ctx.beginPath();
    ctx.arc(p.x, p.y, 6.4, 0, Math.PI * 2);
    ctx.fill();

    if (selectedAgent === p) {
      ctx.strokeStyle = "#38bdf8";
      ctx.lineWidth = 2;
      ctx.beginPath();
      ctx.arc(p.x, p.y, 11, 0, Math.PI * 2);
      ctx.stroke();
    }
  }
}

const CHART_PAD = { left: 32, right: 14, top: 14, bottom: 28 };

function drawChartGridAndTimeAxis(c, canvasEl, data, maxYLeft) {
  const cw = canvasEl.width, ch = canvasEl.height;
  const plotW = cw - CHART_PAD.left - CHART_PAD.right;
  const plotH = ch - CHART_PAD.top - CHART_PAD.bottom;

  c.clearRect(0, 0, cw, ch);
  c.strokeStyle = "rgba(148, 163, 184, 0.18)";
  c.lineWidth = 1;
  c.strokeRect(CHART_PAD.left, CHART_PAD.top, plotW, plotH);

  c.fillStyle = "#64748b";
  c.font = "10px sans-serif";
  c.textAlign = "right";
  c.textBaseline = "middle";
  for (let i = 0; i <= 4; i++) {
    const frac = i / 4;
    const py = CHART_PAD.top + plotH - frac * plotH;
    c.strokeStyle = "rgba(148, 163, 184, 0.08)";
    c.beginPath();
    c.moveTo(CHART_PAD.left, py);
    c.lineTo(CHART_PAD.left + plotW, py);
    c.stroke();
    c.fillText(Math.round(frac * maxYLeft), CHART_PAD.left - 5, py);
  }

  c.textAlign = "center";
  c.textBaseline = "top";
  if (data.length >= 2) {
    const tickCount = Math.min(5, data.length);
    for (let t = 0; t < tickCount; t++) {
      const idx = Math.round((t / Math.max(1, tickCount - 1)) * (data.length - 1));
      const px = CHART_PAD.left + (idx / Math.max(1, data.length - 1)) * plotW;

      c.strokeStyle = "rgba(148, 163, 184, 0.12)";
      c.beginPath();
      c.moveTo(px, CHART_PAD.top);
      c.lineTo(px, CHART_PAD.top + plotH);
      c.stroke();

      c.fillStyle = "#94a3b8";
      c.fillText(data[idx].timeLabel, px, CHART_PAD.top + plotH + 5);
    }
  } else if (data.length === 1) {
    c.fillStyle = "#94a3b8";
    c.fillText(data[0].timeLabel, CHART_PAD.left + 12, CHART_PAD.top + plotH + 5);
  }

  c.fillStyle = "#475569";
  c.font = "9px sans-serif";
  c.textAlign = "right";
  c.fillText("Tempo (Geração · Ciclos)", CHART_PAD.left + plotW, ch - 10);
}

function drawLineSeries(c, canvasEl, data, getter, maxVal, color, dashed = false) {
  const cw = canvasEl.width, ch = canvasEl.height;
  const plotW = cw - CHART_PAD.left - CHART_PAD.right;
  const plotH = ch - CHART_PAD.top - CHART_PAD.bottom;
  if (data.length < 2) return;

  const stepX = plotW / Math.max(1, data.length - 1);
  c.save();
  c.strokeStyle = color;
  c.lineWidth = 2.1;
  if (dashed) c.setLineDash([4, 3]);
  c.beginPath();
  data.forEach((pt, idx) => {
    const px = CHART_PAD.left + idx * stepX;
    const py = CHART_PAD.top + plotH - (clamp(getter(pt), 0, maxVal) / maxVal) * plotH;
    if (idx === 0) c.moveTo(px, py);
    else c.lineTo(px, py);
  });
  c.stroke();
  c.restore();

  c.fillStyle = color;
  data.forEach((pt, idx) => {
    const px = CHART_PAD.left + idx * stepX;
    const py = CHART_PAD.top + plotH - (clamp(getter(pt), 0, maxVal) / maxVal) * plotH;
    c.beginPath();
    c.arc(px, py, 2.0, 0, Math.PI * 2);
    c.fill();
  });
}

function drawCharts() {
  const maxPreyScale = Math.max(100, ...popHistory.map(d => d.prey + 10));
  const maxPredScale = Math.max(18, ...popHistory.map(d => d.preds + 3));
  drawChartGridAndTimeAxis(pcx, popChart, popHistory, maxPreyScale);
  drawLineSeries(pcx, popChart, popHistory, d => d.water, 100, "#0ea5e9", true);
  drawLineSeries(pcx, popChart, popHistory, d => d.prey, maxPreyScale, "#4ade80");
  drawLineSeries(pcx, popChart, popHistory, d => d.preds, maxPredScale, "#f87171");

  const maxDivScale = Math.max(50, ...sciHistory.map(d => d.diversity + 5));
  const maxSpScale = Math.max(8, ...sciHistory.map(d => d.species + 2));
  drawChartGridAndTimeAxis(scx, sciChart, sciHistory, maxDivScale);
  drawLineSeries(scx, sciChart, sciHistory, d => d.diversity, maxDivScale, "#38bdf8");
  drawLineSeries(scx, sciChart, sciHistory, d => d.species, maxSpScale, "#fbbf24");
  drawLineSeries(scx, sciChart, sciHistory, d => d.neutral, 100, "#c084fc");
}

function updateInspector() {
  const card = $("inspectorCard");
  if (!selectedAgent || !selectedAgent.alive) {
    card.classList.add("hidden");
    selectedAgent = null;
    return;
  }
  card.classList.remove("hidden");
  const a = selectedAgent;
  const b = biomeAt(a.x, a.y);
  $("inspTitle").textContent = a.kind === "predator"
    ? `Predador Coevolutivo #${a.id}`
    : `Herbívoro #${a.id} · Espécie #${a.speciesId}`;

  const epiVal = (a.genome.epigeneticMark || 0).toFixed(2);
  const rows = [
    `<div class="insp-row"><span>Bioma atual:</span><strong>${b.name}</strong></div>`,
    `<div class="insp-row"><span>Energia / Hidratação:</span><strong>${a.energy.toFixed(1)} E · ${Math.round(a.hydration)}%</strong></div>`,
    `<div class="insp-row"><span>Idade:</span><strong>${a.age} ciclos</strong></div>`,
    a.kind === "prey"
      ? `<div class="insp-row"><span>Alimentos / Filhos:</span><strong>${a.food} · ${a.children}</strong></div>`
      : `<div class="insp-row"><span>Abates realizados:</span><strong>${a.kills}</strong></div>`,
    `<div class="insp-row"><span>Epigenética (metilação):</span><strong>${epiVal}</strong></div>`,
    `<div class="insp-divider"></div>`,
    `<div class="insp-row"><span>Velocidade / Camuflagem:</span><strong>${Math.round(a.t.speed)} / ${Math.round(a.t.camouflage)}</strong></div>`,
    `<div class="insp-row"><span>Percepção / Metabolismo:</span><strong>${Math.round(a.t.perception)} / ${Math.round(a.t.metabolism)}</strong></div>`,
    `<div class="insp-row"><span>Ornamento / Aprendiz.:</span><strong>${Math.round(a.t.ornament)} / ${Math.round(a.t.plasticity)}</strong></div>`
  ];
  $("inspBody").innerHTML = rows.join("");
}

function updateUI() {
  const season = currentSeason();
  $("seasonBadge").textContent = `Estação: ${season.name} · ${season.desc}`;

  const evBadge = $("eventBadge");
  if (activeEvent.remaining > 0) {
    evBadge.textContent = `${activeEvent.label} (${activeEvent.remaining} ciclos)`;
    evBadge.classList.add("active");
  } else {
    evBadge.textContent = "Ambiente Estável";
    evBadge.classList.remove("active");
  }

  const alivePrey = population.filter(o => o.alive);
  const alivePreds = predators.filter(p => p.alive);
  const preyCount = alivePrey.length;
  const predCount = alivePreds.length;
  const activeSpecies = new Set(alivePrey.map(o => o.speciesId)).size;

  $("generation").textContent = generation;
  $("tick").textContent = tick;
  $("alivePrey").textContent = preyCount;
  $("alivePreds").textContent = predCount;
  $("aliveTotal").textContent = preyCount + predCount;
  $("speciesCount").textContent = activeSpecies;
  $("plantCount").textContent = plants.length;
  $("births").textContent = births;
  $("kills").textContent = kills;

  let avgFit = 0, maxFit = 0;
  if (preyCount) {
    const scores = alivePrey.map(a => computeScore(a));
    avgFit = scores.reduce((s, v) => s + v, 0) / preyCount;
    maxFit = Math.max(...scores);
  }
  $("fitness").textContent = `${avgFit.toFixed(1)} / ${maxFit.toFixed(1)}`;

  let avgPreyE = 0, maxPreyE = 0;
  if (preyCount) {
    const energies = alivePrey.map(a => a.energy);
    avgPreyE = energies.reduce((s, v) => s + v, 0) / preyCount;
    maxPreyE = Math.max(...energies);
  }
  const avgPredE = predCount
    ? alivePreds.reduce((s, p) => s + p.energy, 0) / predCount
    : 0;

  const avgHyd = preyCount
    ? Math.round(alivePrey.reduce((s, a) => s + a.hydration, 0) / preyCount)
    : 0;

  $("waterLevel").textContent = `${Math.round(waterReserve)}%`;
  $("avgHydration").textContent = `${avgHyd}%`;
  const fluxSign = netWaterFlux >= 0 ? "+" : "";
  $("waterFlux").textContent = `${fluxSign}${(netWaterFlux * 100).toFixed(2)}`;

  $("energyPrey").textContent = `${avgPreyE.toFixed(1)} / ${maxPreyE.toFixed(1)}`;
  $("energyPred").textContent = avgPredE.toFixed(1);
  $("energyGained").textContent = `+${avgEnergyGain.toFixed(2)}`;
  $("energySpent").textContent = `-${avgEnergySpent.toFixed(2)}`;

  const totalSelDeaths = starvationDeaths + predationDeaths;
  const selPressure = totalSelDeaths > 0
    ? Math.round((totalSelDeaths / Math.max(1, totalSelDeaths + ageDeaths)) * 100)
    : 0;
  $("natSelStat").textContent = `${selPressure}%`;
  $("natSelCause").textContent = predationDeaths >= starvationDeaths
    ? `Predação (${predationDeaths}) > Fome (${starvationDeaths})`
    : `Escassez (${starvationDeaths}) > Predação (${predationDeaths})`;

  const sexShare = births > 0 ? Math.round((sexualSelections / births) * 100) : 0;
  $("sexSelStat").textContent = `${sexShare}%`;
  $("driftStat").textContent = `${driftEvents} eventos`;

  const avgPreySpd = preyCount ? Math.round(alivePrey.reduce((s, a) => s + a.t.speed, 0) / preyCount) : 0;
  const avgPredSpd = predCount ? Math.round(alivePreds.reduce((s, p) => s + p.t.speed, 0) / predCount) : 0;
  $("coevStat").textContent = `Vel. ${avgPreySpd} vs ${avgPredSpd}`;

  const avgLearned = preyCount
    ? (alivePrey.reduce((s, a) => s + a.learnedGain, 0) / preyCount) * 100
    : 0;
  $("baldwinStat").textContent = `+${avgLearned.toFixed(1)}%`;

  const avgEpi = preyCount
    ? (alivePrey.reduce((s, a) => s + Math.abs(a.genome.epigeneticMark || 0), 0) / preyCount) * 100
    : 0;
  $("epiStat").textContent = `${avgEpi.toFixed(1)}%`;

  const neutralClock = computeNeutralClock(alivePrey);
  $("neutralStat").textContent = neutralClock.toFixed(3);

  const shannon = computeShannonIndex(alivePrey);
  $("shannonStat").textContent = shannon.toFixed(2);

  const renderTraits = (list, fillClass = "") => KEYS.map(k => {
    const avg = list.length
      ? Math.round(list.reduce((s, a) => s + a.t[k], 0) / list.length)
      : 0;
    return `<div class="gene-row">
      <span>${LABELS[k]}</span>
      <div class="bar-bg"><div class="bar-fill ${fillClass}" style="width:${avg}%"></div></div>
      <strong>${avg}</strong>
    </div>`;
  }).join("");

  $("genesPrey").innerHTML = renderTraits(alivePrey, "");
  $("genesPred").innerHTML = renderTraits(alivePreds, "pred-fill");

  updateInspector();
}

function loop() {
  if (!running) return;
  for (let i = 0; i < speed; i++) step();
  drawWorld();
  drawCharts();
  updateUI();
  raf = requestAnimationFrame(loop);
}

function reset() {
  running = false;
  cancelAnimationFrame(raf);
  $("toggleBtn").textContent = "Iniciar";
  generation = 1;
  tick = 0;
  totalTicks = 0;
  births = 0;
  deaths = 0;
  kills = 0;
  starvationDeaths = 0;
  predationDeaths = 0;
  ageDeaths = 0;
  sexualSelections = 0;
  driftEvents = 0;
  avgEnergyGain = 0;
  avgEnergySpent = 0;
  popHistory = [];
  sciHistory = [];
  fullTelemetry = [];
  bestArchive = [];
  logs = [];
  nutrients = [];
  waterReserve = 72;
  netWaterFlux = 0;
  initWaterBodies();
  selectedAgent = null;
  activeEvent = { type: null, label: "Ambiente Estável", remaining: 0 };
  nextSpeciesId = 1;
  knownSpecies = new Set();

  population = Array.from({ length: INITIAL_PREY }, (_, i) =>
    makeAgent(randGenes(), randBrain(false), undefined, undefined, (i % 4) + 1)
  );
  nextSpeciesId = 5;

  plants = Array.from({ length: INITIAL_PLANTS }, () => makePlant());
  predators = Array.from({ length: PREDATOR_INITIAL }, () => makePredator());

  recordChartSample();

  log("Ecossistema Adaptativo v1.2 iniciado: laboratório completo pronto para simulação.", "gen");
  drawWorld();
  drawCharts();
  updateUI();
}

canvas.addEventListener("click", e => {
  const rect = canvas.getBoundingClientRect();
  const sx = (e.clientX - rect.left) * (W / rect.width);
  const sy = (e.clientY - rect.top) * (H / rect.height);
  const pt = { x: sx, y: sy };

  let closest = null, bestD = 22;
  for (const a of population) {
    if (!a.alive) continue;
    const d = dist(pt, a);
    if (d < bestD) { bestD = d; closest = a; }
  }
  for (const p of predators) {
    if (!p.alive) continue;
    const d = dist(pt, p);
    if (d < bestD) { bestD = d; closest = p; }
  }
  selectedAgent = closest;
  drawWorld();
  updateInspector();
});

$("closeInspector").addEventListener("click", () => {
  selectedAgent = null;
  $("inspectorCard").classList.add("hidden");
  drawWorld();
});

$("eventRain").addEventListener("click", () => {
  activeEvent = { type: "rain", label: "Chuva Torrencial (+Água)", remaining: 400 };
  log("Ciclo hidrológico: Chuva Torrencial enchendo lagos e oásis por 400 ciclos!", "gen");
  drawWorld();
  updateUI();
});

$("eventDrought").addEventListener("click", () => {
  activeEvent = { type: "drought", label: "Seca Severa (-75% flora)", remaining: 400 };
  log("Perturbação climática: Seca Severa iniciada por 400 ciclos!", "death");
  updateUI();
});

$("eventBloom").addEventListener("click", () => {
  activeEvent = { type: "bloom", label: "Superfloração (+110% flora)", remaining: 400 };
  for (let i = 0; i < 25 && plants.length < MAX_PLANTS; i++) {
    plants.push(makePlant(undefined, undefined, 0.55));
  }
  log("Perturbação ecológica: Superfloração dispersou nutrientes e sementes.", "evo");
  drawWorld();
  updateUI();
});

$("eventMutation").addEventListener("click", () => {
  activeEvent = { type: "mutation", label: "Radiação Mutagênica (2.8x)", remaining: 350 };
  log("Perturbação genética: Taxa de mutação elevada para acelerar especiação.", "spec");
  updateUI();
});

$("eventApex").addEventListener("click", () => {
  for (let i = 0; i < 3; i++) {
    predators.push(makePredator());
  }
  log("Pressão seletiva: 3 predadores coevolutivos introduzidos no ecossistema.", "death");
  drawWorld();
  updateUI();
});

$("exportCsvBtn").addEventListener("click", () => {
  if (fullTelemetry.length === 0) recordChartSample();
  const headers = ["ciclo_total", "geracao", "presas", "predadores", "especies", "plantas", "agua_percent", "diversidade_genetica", "relogio_molecular", "indice_shannon"];
  const lines = [headers.join(",")];
  for (const r of fullTelemetry) {
    lines.push([r.totalTicks, r.generation, r.prey, r.preds, r.species, r.plants, r.waterReserve, r.diversity, r.neutralClock, r.shannon].join(","));
  }
  const blob = new Blob([lines.join("\n")], { type: "text/csv;charset=utf-8;" });
  const url = URL.createObjectURL(blob);
  const link = document.createElement("a");
  link.href = url;
  link.download = `ecossistema-evolutivo-gen${generation}.csv`;
  link.click();
  URL.revokeObjectURL(url);
  log("Dados científicos exportados em CSV com sucesso.", "gen");
});

$("toggleBtn").addEventListener("click", () => {
  running = !running;
  $("toggleBtn").textContent = running ? "Pausar" : "Iniciar";
  if (running) loop();
});

$("stepBtn").addEventListener("click", () => {
  if (running) return;
  step();
  drawWorld();
  drawCharts();
  updateUI();
});

$("resetBtn").addEventListener("click", reset);

$("speedSlider").addEventListener("input", e => {
  speed = Number(e.target.value);
  $("speedVal").textContent = speed + "x";
});

reset();
})();
```[cite: 15]
