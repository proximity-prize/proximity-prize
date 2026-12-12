import ProximityPrize.SubmissionLower.Jet4_Low77Frobenius
import ProximityPrize.SubmissionLower.Jet4_Low77Slices
import ProximityPrize.SubmissionLower.Jet4_Low77Surface
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCertBase24k

namespace Koala6977.Low.Flag
open MvPolynomial Finset
open Koala6977.Low.Frobenius Koala6977.Low.Bank
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCertBase24k
open K1_13_2_2 (gradeWeight oldWeight)

private theorem box_coords {B J T : ℕ} {m : E4} (h : fitsBox24000 B J T m = true) :
    m ∈ Box4Support B J T := by
  simp only [fitsBox24000,decide_eq_true_eq] at h
  rcases h with ⟨hb,hj,ht⟩
  refine ⟨?_,?_,ht⟩
  · simpa [Finsupp.weight_apply,Finsupp.sum_fintype,gradeWeight] using hb
  · simpa [Finsupp.weight_apply,Finsupp.sum_fintype,oldWeight,Nat.mul_comm] using hj

theorem rect_rank {k ι : Type*} [Field k] [CharP k K1.p]
    (U : Finset ι) (P : ι → Ideal (MvPolynomial (Fin 4) k)) (hP : ∀ i ∈ U, (P i).IsPrime)
    (hh : ∀ i ∈ U, (P i).height ≤ 2) (V : Submodule k (MvPolynomial (Fin 4) k))
    (hV : V ≤ restrictSupport k jetExponents24000) {r : ℕ} (hr : 0 < r)
    (hvan : ∀ f ∈ V, ∀ i (hi : i ∈ U), @MemSymbolicPower 4 k _ (P i) (hP i hi) r f)
    (B J T W : ℕ) (hc : 2*B/r+5*(2*J/r)+9*(2*T/r) < W)
    (hmin : ∀ g : MvPolynomial (Fin 4) k, g ≠ 0 → (∀ i ∈ U, g ∈ P i) → W ≤ linWeight 1 5 9 (shape4 g)) :
    Module.finrank k V ≤ 1911342284634230 - ambCount24000_lb32 B J T := by
  classical
  have hcol : (jetColumns24000 : Set E4) = jetExponents24000 := by ext; simp [jetColumns24000]
  let S := jetColumns24000.filter (fun m => fitsBox24000 B J T m)
  have h := flag_rank U P hP hh V jetColumns24000 S (hcol.symm ▸ hV) (filter_subset _ _)
    r B J T hr (fun _ => True)
    (fun m hm => ⟨box_coords (mem_filter.mp hm).2,trivial⟩) hvan (by
      intro t ht _ g hg hmem hb hj hT
      have hm := hmin g hg hmem
      have hT' := (Nat.div_le_div_right (Nat.mul_le_mul_left 2 ht) (c:=r))
      unfold linWeight at hm
      omega)
  have hcard : S.card = ambCount24000 B J T := rfl
  rw [hcard,jetColumns24000_card] at h
  have := ambCount24000_lb32_le B J T
  omega

theorem rank_zero_of_weight {k ι : Type*} [Field k] [CharP k K1.p]
    (U : Finset ι) (P : ι → Ideal (MvPolynomial (Fin 4) k)) (hP : ∀ i ∈ U, (P i).IsPrime)
    (hh : ∀ i ∈ U, (P i).height ≤ 2) (V : Submodule k (MvPolynomial (Fin 4) k))
    (hV : V ≤ restrictSupport k jetExponents24000) {r : ℕ} (hr : 526 ≤ r)
    (hvan : ∀ f ∈ V, ∀ i (hi : i ∈ U), @MemSymbolicPower 4 k _ (P i) (hP i hi) r f)
    (hmin : ∀ g : MvPolynomial (Fin 4) k, g ≠ 0 → (∀ i ∈ U, g ∈ P i) → 535 ≤ linWeight 1 5 9 (shape4 g)) :
    Module.finrank k V = 0 := by
  have hv : V = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    by_contra hf0
    have hfbox : f ∈ Box4Submodule k 32160 13920 4320 := by
      apply (mem_restrictSupport_iff _).mpr
      intro m hm
      obtain ⟨hb,hj,ht,_⟩ := (mem_restrictSupport_iff k).mp (hV hf) hm
      exact box_coords (by simpa [fitsBox24000] using And.intro hb (And.intro hj ht))
    obtain ⟨hb,hj,ht⟩ := mem_box4Submodule_iff.mp hfbox
    obtain ⟨g,hg,hm,hB,hJ,hT⟩ := shape_extract_K1p U P hP hh (by omega : 0 < r) hf0 hb hj (hvan _ hf)
    have hW := hmin g hg hm
    have bound (x : ℕ) : 2*x/r ≤ 2*x/526 := Nat.div_le_div_left hr (by decide)
    have ht' := (Nat.div_le_div_right (Nat.mul_le_mul_left 2 ht) (c:=r)).trans (bound 4320)
    have x : (shape4 g).b ≤ 2*32160/526 := hB.trans ((min_le_left _ _).trans (bound _))
    have y : (shape4 g).j ≤ 2*13920/526 := hJ.trans ((min_le_left _ _).trans (bound _))
    unfold linWeight at hW
    omega
  rw [hv,finrank_bot]

end Koala6977.Low.Flag
namespace Koala6977.Low.Kill
open Koala6977.Low.Bank
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

def denomNat (u : ℕ) : ℕ :=
  let q := u / 6
  let r := u % 6
  let qm1 := q - 1
  let qm2 := q - 2
  1 + r * (r + 1) / 2 + q * (22 + 7 * r + r * (r - 1) / 2) +
    (57 + 6 * r) * (q * qm1 / 2) + 6 * q * qm1 * qm2


def denomSub (v sub : ℕ) : ℕ :=
  if v < sub then 0 else denomNat (v - sub)


def cumulNatPure (d u : ℕ) : ℕ :=
  let v := min u (3 * d)
  let pos := denomNat v + denomSub v (2 * d + 3) + denomSub v (2 * d + 4) + denomSub v (2 * d + 5)
  let neg := denomSub v (d + 1) + denomSub v (d + 2) + denomSub v (d + 3) + denomSub v (3 * d + 6)
  pos - neg


def cappedNatPure (d u cap : ℕ) : ℕ :=
  let c1 := cumulNatPure d u
  let s := 3 * (cap + 1)
  if d < cap + 1 || u < s then c1
  else c1 - cumulNatPure (d - cap - 1) (u - s)


def exact4dO1_8000 (b j t : ℕ) : ℕ :=
  let K := min (min t b) (j / 3) + 1
  let d1 := K * (K - 1) / 2
  let d2 := K * (K - 1) * (2 * K - 1) / 6
  let d3 := d1 * d1
  let C := j + 2
  let C2 := C * C
  let bb2 := 2 * b + 2
  let pos := bb2 * C2 * K + (C2 + 6 * j * C) * d1 + 9 * bb2 * d2 + 9 * d3
  let neg := j * C2 * K + 6 * bb2 * C * d1 + (9 * j + 6 * C) * d2
  let jpar := j % 2
  let k0 := 1 - jpar
  let cntOdd := (K + jpar) / 2
  let sumK := cntOdd * (k0 + cntOdd - 1)
  let oddCorr := (bb2 - j) * cntOdd + sumK
  (pos - neg - oddCorr) / 8


def cap24000 (q : ℕ) : ℕ := if q < 28800 then 13920 else (1041100 - 26 * q) / 25


def taperSumLB32_24k (B J T : ℕ) : ℕ :=
  let rem := B - 28799
  (List.range 32).foldl (fun acc i =>
    let prev := 28799 + (rem * i) / 32
    let cur := 28799 + (rem * (i + 1)) / 32
    acc + (cur - prev) * cappedNatPure (cap24000 cur) J T) 0


def ambCount24000_lb32 (B J T : ℕ) : ℕ :=
  let Bb := min B 32160
  let Jj := min (min J 13920) Bb
  let Tt := min T 4320
  if Bb < 28800 then exact4dO1_8000 Bb Jj Tt
  else exact4dO1_8000 28799 Jj Tt + taperSumLB32_24k Bb Jj Tt


structure Rect where
  b : Nat
  j : Nat
  t : Nat
  fee : Nat
deriving Inhabited

def rectOK (r : Nat) (q : Rect) : Bool :=
  2*q.b/r + 5*(2*q.j/r) + 9*(2*q.t/r) < 535 &&
    1911342284634230 - ambCount24000_lb32 q.b q.j q.t ≤ q.fee

def binB (i : Nat) := max ((32*i+1)/2) (535-5*(32*i+31))
def binJ (i : Nat) := 32*i
def baseOrder (g : Nat) := 3+12*g

def groupBound (bi g : Nat) :=
  let r := baseOrder g
  (1911342284634230 - ambCount24000_lb32 32160 13920 (r-1)) +
    projStrips (binB bi) (binJ bi) r 32 ((r+31)/32) 0


def rectangleBlock0 (r : Nat) : Rect :=
  (bif Nat.ble r 18 then (bif Nat.ble r 10 then (bif Nat.ble r 6 then (bif Nat.ble r 4 then (bif Nat.ble r 3 then ⟨244,91,13,1911342280709771⟩ else ⟨343,121,15,1911342272835498⟩) else (bif Nat.ble r 5 then ⟨407,152,22,1911342255545819⟩ else ⟨515,182,23,1911342225885680⟩)) else (bif Nat.ble r 8 then (bif Nat.ble r 7 then ⟨570,213,31,1911342174816278⟩ else ⟨667,247,31,1911342100495430⟩) else (bif Nat.ble r 9 then ⟨733,274,40,1911341987445772⟩ else ⟨834,309,39,1911341837291710⟩))) else (bif Nat.ble r 14 then (bif Nat.ble r 12 then (bif Nat.ble r 11 then ⟨896,335,49,1911341625551680⟩ else ⟨1001,371,47,1911341360081414⟩) else (bif Nat.ble r 13 then ⟨1059,396,58,1911341004443075⟩ else ⟨1168,433,55,1911340575825842⟩)) else (bif Nat.ble r 16 then (bif Nat.ble r 15 then ⟨1222,457,67,1911340022622050⟩ else ⟨1335,495,63,1911339374646742⟩) else (bif Nat.ble r 17 then ⟨1385,518,76,1911338561782127⟩ else ⟨1502,557,71,1911337629826310⟩)))) else (bif Nat.ble r 26 then (bif Nat.ble r 22 then (bif Nat.ble r 20 then (bif Nat.ble r 19 then ⟨1548,579,85,1911336486810113⟩ else ⟨1669,619,79,1911335197807190⟩) else (bif Nat.ble r 21 then ⟨1711,640,94,1911333645783979⟩ else ⟨1836,681,87,1911331918192474⟩)) else (bif Nat.ble r 24 then (bif Nat.ble r 23 then ⟨1874,701,103,1911329869975246⟩ else ⟨2003,743,95,1911327613745702⟩) else (bif Nat.ble r 25 then ⟨2037,762,112,1911324973846334⟩ else ⟨2170,805,103,1911322090390862⟩))) else (bif Nat.ble r 30 then (bif Nat.ble r 28 then (bif Nat.ble r 27 then ⟨2200,823,121,1911318755053478⟩ else ⟨2337,867,111,1911315137212390⟩) else (bif Nat.ble r 29 then ⟨2363,884,130,1911310994443547⟩ else ⟨2504,929,119,1911306526455170⟩)) else (bif Nat.ble r 32 then (bif Nat.ble r 31 then ⟨2526,945,139,1911301456057490⟩ else ⟨2671,991,127,1911296013524534⟩) else (bif Nat.ble r 33 then ⟨2689,1006,148,1911289887126625⟩ else ⟨2838,1053,135,1911283336986262⟩)))))


def rectangleBlock1 (r : Nat) : Rect :=
  (bif Nat.ble r 50 then (bif Nat.ble r 42 then (bif Nat.ble r 38 then (bif Nat.ble r 36 then (bif Nat.ble r 35 then ⟨2852,1067,157,1911276018076615⟩ else ⟨3005,1115,143,1911268218566582⟩) else (bif Nat.ble r 37 then ⟨3015,1128,166,1911259562523227⟩ else ⟨3172,1177,151,1911250363152170⟩)) else (bif Nat.ble r 40 then (bif Nat.ble r 39 then ⟨3178,1189,175,1911240217276838⟩ else ⟨3339,1239,159,1911229458790150⟩) else (bif Nat.ble r 41 then ⟨3341,1250,184,1911217662337664⟩ else ⟨3506,1301,167,1911205176688094⟩))) else (bif Nat.ble r 46 then (bif Nat.ble r 44 then (bif Nat.ble r 43 then ⟨3504,1311,193,1911191560900796⟩ else ⟨3673,1363,175,1911177171214022⟩) else (bif Nat.ble r 45 then ⟨3667,1372,202,1911161559350899⟩ else ⟨3840,1425,183,1911145079896402⟩)) else (bif Nat.ble r 48 then (bif Nat.ble r 47 then ⟨3830,1433,211,1911127287267778⟩ else ⟨4007,1487,191,1911108523424150⟩) else (bif Nat.ble r 49 then ⟨3993,1494,220,1911088357420547⟩ else ⟨4174,1549,199,1911067105646630⟩)))) else (bif Nat.ble r 58 then (bif Nat.ble r 54 then (bif Nat.ble r 52 then (bif Nat.ble r 51 then ⟨4385,1555,203,1911044360558282⟩ else ⟨4341,1611,207,1911020413573654⟩) else (bif Nat.ble r 53 then ⟨4557,1616,211,1910994867419042⟩ else ⟨4508,1673,215,1910968017375482⟩)) else (bif Nat.ble r 56 then (bif Nat.ble r 55 then ⟨4729,1677,219,1910939449658885⟩ else ⟨4675,1735,223,1910909470382822⟩) else (bif Nat.ble r 57 then ⟨4901,1738,227,1910877652333013⟩ else ⟨4842,1797,231,1910844309086830⟩))) else (bif Nat.ble r 62 then (bif Nat.ble r 60 then (bif Nat.ble r 59 then ⟨5073,1799,235,1910809003665438⟩ else ⟨5009,1859,239,1910772053139110⟩) else (bif Nat.ble r 61 then ⟨5245,1860,243,1910733015049206⟩ else ⟨5176,1921,247,1910692205351714⟩)) else (bif Nat.ble r 64 then (bif Nat.ble r 63 then ⟨5417,1921,251,1910649181046165⟩ else ⟨5343,1983,255,1910604251697142⟩) else (bif Nat.ble r 65 then ⟨5589,1982,259,1910556979387205⟩ else ⟨5510,2045,263,1910507661308342⟩)))))


def rectangleBlock2 (r : Nat) : Rect :=
  (bif Nat.ble r 82 then (bif Nat.ble r 74 then (bif Nat.ble r 70 then (bif Nat.ble r 68 then (bif Nat.ble r 67 then ⟨5594,2076,267,1910455860764359⟩ else ⟨5677,2107,271,1910401886478710⟩) else (bif Nat.ble r 69 then ⟨5761,2138,275,1910345274207869⟩ else ⟨5844,2169,279,1910286362662090⟩)) else (bif Nat.ble r 72 then (bif Nat.ble r 71 then ⟨5928,2200,283,1910224649548545⟩ else ⟨6011,2231,287,1910160508472774⟩) else (bif Nat.ble r 73 then ⟨6095,2262,291,1910093396965615⟩ else ⟨6178,2293,295,1910023725685502⟩))) else (bif Nat.ble r 78 then (bif Nat.ble r 76 then (bif Nat.ble r 75 then ⟨6262,2324,299,1909950909798755⟩ else ⟨6345,2355,303,1909875399235462⟩) else (bif Nat.ble r 77 then ⟨6429,2386,307,1909796564548089⟩ else ⟨6512,2417,311,1909714897218290⟩)) else (bif Nat.ble r 80 then (bif Nat.ble r 79 then ⟨6596,2448,315,1909629720874189⟩ else ⟨6679,2479,319,1909541570890070⟩) else (bif Nat.ble r 81 then ⟨6763,2510,323,1909449721598075⟩ else ⟨6846,2541,327,1909354754667334⟩)))) else (bif Nat.ble r 90 then (bif Nat.ble r 86 then (bif Nat.ble r 84 then (bif Nat.ble r 83 then ⟨6930,2572,331,1909255892701215⟩ else ⟨7013,2603,335,1909153766127062⟩) else (bif Nat.ble r 85 then ⟨7097,2634,339,1909047543325525⟩ else ⟨7180,2665,343,1908937906006682⟩)) else (bif Nat.ble r 88 then (bif Nat.ble r 87 then ⟨7264,2696,347,1908823965773369⟩ else ⟨7347,2727,351,1908706458204070⟩) else (bif Nat.ble r 89 then ⟨7431,2758,355,1908584435507559⟩ else ⟨7514,2789,359,1908458689777550⟩))) else (bif Nat.ble r 94 then (bif Nat.ble r 92 then (bif Nat.ble r 91 then ⟨7598,2820,363,1908328211151355⟩ else ⟨7681,2851,367,1908193850945894⟩) else (bif Nat.ble r 93 then ⟨7765,2882,371,1908054534488465⟩ else ⟨7848,2913,375,1907911175088322⟩)) else (bif Nat.ble r 96 then (bif Nat.ble r 95 then ⟨7932,2944,379,1907762630463045⟩ else ⟨8015,2975,383,1907609878744502⟩) else (bif Nat.ble r 97 then ⟨8099,3006,387,1907451707179699⟩ else ⟨8182,3037,391,1907289161614550⟩)))))


def rectangleBlock3 (r : Nat) : Rect :=
  (bif Nat.ble r 114 then (bif Nat.ble r 106 then (bif Nat.ble r 102 then (bif Nat.ble r 100 then (bif Nat.ble r 99 then ⟨8266,3068,395,1907120955903479⟩ else ⟨8349,3099,399,1906948206559030⟩) else (bif Nat.ble r 101 then ⟨8433,3130,403,1906769551059885⟩ else ⟨8516,3161,407,1906586179598954⟩)) else (bif Nat.ble r 104 then (bif Nat.ble r 103 then ⟨8600,3192,411,1906396650234865⟩ else ⟨8683,3223,415,1906202229915782⟩) else (bif Nat.ble r 105 then ⟨8767,3254,419,1906001394174815⟩ else ⟨8850,3285,423,1905795489851422⟩))) else (bif Nat.ble r 110 then (bif Nat.ble r 108 then (bif Nat.ble r 107 then ⟨8934,3316,427,1905582906786579⟩ else ⟨9017,3347,431,1905365074908230⟩) else (bif Nat.ble r 109 then ⟨9101,3378,435,1905140295137449⟩ else ⟨9184,3409,439,1904910083749010⟩)) else (bif Nat.ble r 112 then (bif Nat.ble r 111 then ⟨9268,3440,443,1904672649455165⟩ else ⟨9351,3471,447,1904429598197014⟩) else (bif Nat.ble r 113 then ⟨9435,3502,451,1904179043127915⟩ else ⟨9518,3533,455,1903922683235942⟩)))) else (bif Nat.ble r 122 then (bif Nat.ble r 118 then (bif Nat.ble r 116 then (bif Nat.ble r 115 then ⟨9602,3564,459,1903658532704335⟩ else ⟨9685,3595,463,1903388387009942⟩) else (bif Nat.ble r 117 then ⟨9769,3626,467,1903110157893509⟩ else ⟨9852,3657,471,1902825740823610⟩)) else (bif Nat.ble r 120 then (bif Nat.ble r 119 then ⟨9936,3688,475,1902532941564969⟩ else ⟨10019,3719,479,1902233759141990⟩) else (bif Nat.ble r 121 then ⟨10103,3750,483,1901925889748695⟩ else ⟨10186,3781,487,1901611439590574⟩))) else (bif Nat.ble r 126 then (bif Nat.ble r 124 then (bif Nat.ble r 123 then ⟨10270,3812,491,1901287991635115⟩ else ⟨10353,3843,495,1900957762955302⟩) else (bif Nat.ble r 125 then ⟨10437,3874,499,1900618219575105⟩ else ⟨10520,3905,503,1900271693182562⟩)) else (bif Nat.ble r 128 then (bif Nat.ble r 127 then ⟨10604,3936,507,1899915529079989⟩ else ⟨10687,3967,511,1899552177379190⟩) else (bif Nat.ble r 129 then ⟨10771,3998,515,1899178858821539⟩ else ⟨10854,4029,519,1898798145812470⟩)))))


def rectangleBlock4 (r : Nat) : Rect :=
  (bif Nat.ble r 146 then (bif Nat.ble r 138 then (bif Nat.ble r 134 then (bif Nat.ble r 132 then (bif Nat.ble r 131 then ⟨10938,4060,523,1898407130631975⟩ else ⟨11021,4091,527,1898008511910134⟩) else (bif Nat.ble r 133 then ⟨11105,4122,531,1897599249503965⟩ else ⟨11188,4153,535,1897182172260362⟩)) else (bif Nat.ble r 136 then (bif Nat.ble r 135 then ⟨11272,4184,539,1896754103590625⟩ else ⟨11355,4215,543,1896318006611782⟩) else (bif Nat.ble r 137 then ⟨11439,4246,547,1895870564205519⟩ else ⟨11522,4277,551,1895414877873470⟩))) else (bif Nat.ble r 142 then (bif Nat.ble r 140 then (bif Nat.ble r 139 then ⟨11606,4308,555,1894947485822659⟩ else ⟨11689,4339,559,1894471632114950⟩) else (bif Nat.ble r 141 then ⟨11773,4370,563,1893983706076505⟩ else ⟨11856,4401,567,1893487098566194⟩)) else (bif Nat.ble r 144 then (bif Nat.ble r 143 then ⟨11940,4432,571,1892978045761965⟩ else ⟨12023,4463,575,1892460089617622⟩) else (bif Nat.ble r 145 then ⟨12107,4494,579,1891929308834395⟩ else ⟨12190,4525,583,1891389400820102⟩)))) else (bif Nat.ble r 154 then (bif Nat.ble r 150 then (bif Nat.ble r 148 then (bif Nat.ble r 147 then ⟨12274,4556,587,1890836282409599⟩ else ⟨12357,4587,591,1890273810884950⟩) else (bif Nat.ble r 149 then ⟨12441,4618,595,1889697736763829⟩ else ⟨12524,4649,599,1889112081683930⟩)) else (bif Nat.ble r 152 then (bif Nat.ble r 151 then ⟨12608,4680,603,1888512425333785⟩ else ⟨12691,4711,607,1887902958249254⟩) else (bif Nat.ble r 153 then ⟨12775,4742,611,1887279084716615⟩ else ⟨12858,4773,615,1886645168773582⟩))) else (bif Nat.ble r 158 then (bif Nat.ble r 156 then (bif Nat.ble r 155 then ⟨12942,4804,619,1885996434669915⟩ else ⟨13025,4835,623,1885337424610022⟩) else (bif Nat.ble r 157 then ⟨13109,4866,627,1884663178111729⟩ else ⟨13192,4897,631,1883978420272130⟩)) else (bif Nat.ble r 160 then (bif Nat.ble r 159 then ⟨13276,4928,635,1883278001120549⟩ else ⟨13359,4959,639,1882566833433910⟩) else (bif Nat.ble r 161 then ⟨13443,4990,643,1881839572935315⟩ else ⟨13526,5021,647,1881101324929814⟩)))))


def rectangleBlock5 (r : Nat) : Rect :=
  (bif Nat.ble r 178 then (bif Nat.ble r 170 then (bif Nat.ble r 166 then (bif Nat.ble r 164 then (bif Nat.ble r 163 then ⟨13610,5052,651,1880346545955415⟩ else ⟨13693,5083,655,1879580538754742⟩) else (bif Nat.ble r 165 then ⟨13777,5114,659,1878797555740685⟩ else ⟨13860,5145,663,1878003102064042⟩)) else (bif Nat.ble r 168 then (bif Nat.ble r 167 then ⟨13944,5176,667,1877191221011409⟩ else ⟨14027,5207,671,1876367625173510⟩) else (bif Nat.ble r 169 then ⟨14111,5238,675,1875526143648319⟩ else ⟨14194,5269,679,1874672701559390⟩))) else (bif Nat.ble r 174 then (bif Nat.ble r 172 then (bif Nat.ble r 171 then ⟨14278,5300,683,1873800908692595⟩ else ⟨14361,5331,687,1872916907858374⟩) else (bif Nat.ble r 173 then ⟨14445,5362,691,1872014084345865⟩ else ⟨14528,5393,695,1871098803867602⟩)) else (bif Nat.ble r 176 then (bif Nat.ble r 175 then ⟨14612,5424,699,1870164221970205⟩ else ⟨14695,5455,703,1869216932544662⟩) else (bif Nat.ble r 177 then ⟨14779,5486,707,1868249856088139⟩ else ⟨14862,5517,711,1867269820007590⟩)))) else (bif Nat.ble r 186 then (bif Nat.ble r 182 then (bif Nat.ble r 180 then (bif Nat.ble r 179 then ⟨14946,5548,715,1866269504382639⟩ else ⟨15029,5579,719,1865255975534870⟩) else (bif Nat.ble r 181 then ⟨15113,5610,723,1864221667697125⟩ else ⟨15196,5641,727,1863173891565434⟩)) else (bif Nat.ble r 184 then (bif Nat.ble r 183 then ⟨15280,5672,731,1862104830035465⟩ else ⟨15363,5703,735,1861022043698662⟩) else (bif Nat.ble r 185 then ⟨15447,5734,739,1859917458561975⟩ else ⟨15530,5765,743,1858798890694382⟩))) else (bif Nat.ble r 190 then (bif Nat.ble r 188 then (bif Nat.ble r 187 then ⟨15614,5796,747,1857658003601419⟩ else ⟨15697,5827,751,1856502874472870⟩) else (bif Nat.ble r 189 then ⟨15781,5858,755,1855324898639009⟩ else ⟨15864,5889,759,1854132420114850⟩)) else (bif Nat.ble r 192 then (bif Nat.ble r 191 then ⟨15948,5920,763,1852916560320405⟩ else ⟨16031,5951,767,1851685935861494⟩) else (bif Nat.ble r 193 then ⟨16115,5982,771,1850431388451715⟩ else ⟨16198,6013,775,1849161813114422⟩)))))


def rectangleBlock6 (r : Nat) : Rect :=
  (bif Nat.ble r 210 then (bif Nat.ble r 202 then (bif Nat.ble r 198 then (bif Nat.ble r 196 then (bif Nat.ble r 195 then ⟨16282,6044,779,1847867765999495⟩ else ⟨16365,6075,783,1846558426435702⟩) else (bif Nat.ble r 197 then ⟨16449,6106,787,1845224059090749⟩ else ⟨16532,6137,791,1843874133547850⟩)) else (bif Nat.ble r 200 then (bif Nat.ble r 199 then ⟨16616,6168,795,1842498617012929⟩ else ⟨16699,6199,799,1841107275333830⟩) else (bif Nat.ble r 201 then ⟨16783,6230,803,1839689772213935⟩ else ⟨16866,6261,807,1838256175837054⟩))) else (bif Nat.ble r 206 then (bif Nat.ble r 204 then (bif Nat.ble r 203 then ⟨16950,6292,811,1836795840302115⟩ else ⟨17033,6323,815,1835319142261382⟩) else (bif Nat.ble r 205 then ⟨17117,6354,819,1833815120046265⟩ else ⟨17200,6385,823,1832294464971122⟩)) else (bif Nat.ble r 208 then (bif Nat.ble r 207 then ⟨17284,6416,827,1830745893375629⟩ else ⟨17367,6447,831,1829180417491030⟩) else (bif Nat.ble r 209 then ⟨17451,6478,835,1827586425379899⟩ else ⟨17534,6509,839,1825975256506310⟩)))) else (bif Nat.ble r 218 then (bif Nat.ble r 214 then (bif Nat.ble r 212 then (bif Nat.ble r 211 then ⟨17618,6540,843,1824334964309215⟩ else ⟨17701,6571,847,1822677221862614⟩) else (bif Nat.ble r 213 then ⟨17785,6602,851,1820989741574165⟩ else ⟨17868,6633,855,1819284536566042⟩)) else (bif Nat.ble r 216 then (bif Nat.ble r 215 then ⟨17952,6664,859,1817548971745785⟩ else ⟨18035,6695,863,1815795406783142⟩) else (bif Nat.ble r 217 then ⟨18119,6726,867,1814010852555559⟩ else ⟨18202,6757,871,1812208021840910⟩))) else (bif Nat.ble r 222 then (bif Nat.ble r 220 then (bif Nat.ble r 219 then ⟨18286,6788,875,1810373564895419⟩ else ⟨18369,6819,879,1808520554226790⟩) else (bif Nat.ble r 221 then ⟨18453,6850,883,1806635272817745⟩ else ⟨18536,6881,887,1804731159588674⟩)) else (bif Nat.ble r 224 then (bif Nat.ble r 223 then ⟨18620,6912,891,1802794123535365⟩ else ⟨18703,6943,895,1800837976734902⟩) else (bif Nat.ble r 225 then ⟨18787,6974,899,1798848247421555⟩ else ⟨18870,7005,903,1796839127634262⟩)))))


def rectangleBlock7 (r : Nat) : Rect :=
  (bif Nat.ble r 242 then (bif Nat.ble r 234 then (bif Nat.ble r 230 then (bif Nat.ble r 228 then (bif Nat.ble r 227 then ⟨18954,7036,907,1794795758010039⟩ else ⟨19037,7067,911,1792732717415990⟩) else (bif Nat.ble r 229 then ⟨19121,7098,915,1790634751994989⟩ else ⟨19204,7129,919,1788516834369770⟩)) else (bif Nat.ble r 232 then (bif Nat.ble r 231 then ⟨19288,7160,923,1786363309231025⟩ else ⟨19371,7191,927,1784189549945734⟩) else (bif Nat.ble r 233 then ⟨19455,7222,931,1781979492733215⟩ else ⟨19538,7253,935,1779748918754462⟩))) else (bif Nat.ble r 238 then (bif Nat.ble r 236 then (bif Nat.ble r 235 then ⟨19622,7284,939,1777481348677075⟩ else ⟨19705,7315,943,1775192978566982⟩) else (bif Nat.ble r 237 then ⟨19789,7346,947,1772866906398569⟩ else ⟨19872,7377,951,1770519750314770⟩)) else (bif Nat.ble r 240 then (bif Nat.ble r 239 then ⟨19956,7408,955,1768134178394109⟩ else ⟨20039,7439,959,1765727238089750⟩) else (bif Nat.ble r 241 then ⟨20123,7470,963,1763281160320555⟩ else ⟨20206,7501,967,1760813429144294⟩)))) else (bif Nat.ble r 250 then (bif Nat.ble r 246 then (bif Nat.ble r 244 then (bif Nat.ble r 243 then ⟨20290,7532,971,1758305830995215⟩ else ⟨20373,7563,975,1755776293891222⟩) else (bif Nat.ble r 245 then ⟨20457,7594,979,1753206152395845⟩ else ⟨20540,7625,983,1750613785903802⟩)) else (bif Nat.ble r 248 then (bif Nat.ble r 247 then ⟨20624,7656,987,1747980069660649⟩ else ⟨20707,7687,991,1745323841915750⟩) else (bif Nat.ble r 249 then ⟨20791,7718,995,1742625511088279⟩ else ⟨20874,7749,999,1739904381821230⟩))) else (bif Nat.ble r 254 then (bif Nat.ble r 252 then (bif Nat.ble r 251 then ⟨20958,7780,1003,1737140388137835⟩ else ⟨21041,7811,1007,1734353308674854⟩) else (bif Nat.ble r 253 then ⟨21125,7842,1011,1731522595428865⟩ else ⟨21208,7873,1015,1728668508691682⟩)) else (bif Nat.ble r 256 then (bif Nat.ble r 255 then ⟨21292,7904,1019,1725770010741365⟩ else ⟨21375,7935,1023,1722847851247222⟩) else (bif Nat.ble r 257 then ⟨21459,7966,1027,1719880495015779⟩ else ⟨21542,7997,1031,1716889188877430⟩)))))


def rectangleBlock8 (r : Nat) : Rect :=
  (bif Nat.ble r 274 then (bif Nat.ble r 266 then (bif Nat.ble r 262 then (bif Nat.ble r 260 then (bif Nat.ble r 259 then ⟨21626,8028,1035,1713851892352999⟩ else ⟨21709,8059,1039,1710790357278710⟩) else (bif Nat.ble r 261 then ⟨21793,8090,1043,1707682030014365⟩ else ⟨21876,8121,1047,1704549175307914⟩)) else (bif Nat.ble r 264 then (bif Nat.ble r 263 then ⟨21960,8152,1051,1701368718421665⟩ else ⟨22043,8183,1055,1698163444982342⟩) else (bif Nat.ble r 265 then ⟨22127,8214,1059,1694909751157135⟩ else ⟨22210,8245,1063,1691630951479742⟩))) else (bif Nat.ble r 270 then (bif Nat.ble r 268 then (bif Nat.ble r 267 then ⟨22294,8276,1067,1688302904963459⟩ else ⟨22377,8307,1071,1684949463138310⟩) else (bif Nat.ble r 269 then ⟨22461,8338,1075,1681545939743769⟩ else ⟨22544,8369,1079,1678116731456690⟩)) else (bif Nat.ble r 272 then (bif Nat.ble r 271 then ⟨22628,8400,1083,1674636598561645⟩ else ⟨22711,8431,1087,1671130491093974⟩) else (bif Nat.ble r 273 then ⟨22795,8462,1091,1667572607641115⟩ else ⟨22878,8493,1095,1663988459869702⟩)))) else (bif Nat.ble r 282 then (bif Nat.ble r 278 then (bif Nat.ble r 276 then (bif Nat.ble r 275 then ⟨22962,8524,1099,1660351676366655⟩ else ⟨23045,8555,1103,1656688338763862⟩) else (bif Nat.ble r 277 then ⟨23129,8586,1107,1652971497283189⟩ else ⟨23212,8617,1111,1649227811916890⟩)) else (bif Nat.ble r 280 then (bif Nat.ble r 279 then ⟨23296,8648,1115,1645429746096089⟩ else ⟨23379,8679,1119,1641604546629670⟩) else (bif Nat.ble r 281 then ⟨23463,8710,1123,1637724081671175⟩ else ⟨23546,8741,1127,1633816193363534⟩))) else (bif Nat.ble r 286 then (bif Nat.ble r 284 then (bif Nat.ble r 283 then ⟨23630,8772,1131,1629852146034715⟩ else ⟨23713,8803,1135,1625860385740262⟩) else (bif Nat.ble r 285 then ⟨23797,8834,1139,1621811564373425⟩ else ⟨23880,8865,1143,1617734740542082⟩)) else (bif Nat.ble r 288 then (bif Nat.ble r 287 then ⟨23964,8896,1147,1613599945034469⟩ else ⟨24047,8927,1151,1609436857711670⟩) else (bif Nat.ble r 289 then ⟨24131,8958,1155,1605214879525459⟩ else ⟨24214,8989,1159,1600964320352150⟩)))))


def rectangleBlock9 (r : Nat) : Rect :=
  (bif Nat.ble r 306 then (bif Nat.ble r 298 then (bif Nat.ble r 294 then (bif Nat.ble r 292 then (bif Nat.ble r 291 then ⟨24298,9020,1163,1596653942514455⟩ else ⟨24381,9051,1167,1592314694727094⟩) else (bif Nat.ble r 293 then ⟨24465,9082,1171,1587914691829965⟩ else ⟨24548,9113,1175,1583485530260522⟩)) else (bif Nat.ble r 296 then (bif Nat.ble r 295 then ⟨24632,9144,1179,1578994668460945⟩ else ⟨24715,9175,1183,1574474359536902⟩) else (bif Nat.ble r 297 then ⟨24799,9206,1187,1569891396556799⟩ else ⟨24882,9237,1191,1565278698301150⟩))) else (bif Nat.ble r 302 then (bif Nat.ble r 300 then (bif Nat.ble r 299 then ⟨24966,9268,1195,1560602383427379⟩ else ⟨25049,9299,1199,1555896045458630⟩) else (bif Nat.ble r 301 then ⟨25133,9330,1203,1551125119542985⟩ else ⟨25216,9361,1207,1546323883075154⟩)) else (bif Nat.ble r 304 then (bif Nat.ble r 303 then ⟨25300,9392,1211,1541457078534365⟩ else ⟨25383,9423,1215,1536559676376982⟩) else (bif Nat.ble r 305 then ⟨25467,9454,1219,1531595717192715⟩ else ⟨25550,9485,1223,1526600873750822⟩)))) else (bif Nat.ble r 314 then (bif Nat.ble r 310 then (bif Nat.ble r 308 then (bif Nat.ble r 307 then ⟨25634,9516,1227,1521538475469679⟩ else ⟨25717,9547,1231,1516444906743830⟩) else (bif Nat.ble r 309 then ⟨25801,9578,1235,1511282776477349⟩ else ⟨25884,9609,1239,1506089190063610⟩)) else (bif Nat.ble r 312 then (bif Nat.ble r 311 then ⟨25968,9640,1243,1500826026488265⟩ else ⟨26051,9671,1247,1495531121578214⟩) else (bif Nat.ble r 313 then ⟨26135,9702,1251,1490165614935415⟩ else ⟨26218,9733,1255,1484768082316142⟩))) else (bif Nat.ble r 318 then (bif Nat.ble r 316 then (bif Nat.ble r 315 then ⟨26302,9764,1259,1479298914412235⟩ else ⟨26385,9795,1263,1473797436466342⟩) else (bif Nat.ble r 317 then ⟨26469,9826,1267,1468223280672609⟩ else ⟨26552,9857,1271,1462616531378210⟩)) else (bif Nat.ble r 320 then (bif Nat.ble r 319 then ⟨26636,9888,1275,1456936052630869⟩ else ⟨26719,9919,1279,1451222697561590⟩) else (bif Nat.ble r 321 then ⟨26803,9950,1283,1445434552361795⟩ else ⟨26886,9981,1287,1439613248686774⟩)))))


def rectangleBlock10 (r : Nat) : Rect :=
  (bif Nat.ble r 338 then (bif Nat.ble r 330 then (bif Nat.ble r 326 then (bif Nat.ble r 324 then (bif Nat.ble r 323 then ⟨26970,10012,1291,1433716085100615⟩ else ⟨27053,10043,1295,1427785481584502⟩) else (bif Nat.ble r 325 then ⟨27137,10074,1299,1421777939243005⟩ else ⟨27220,10105,1303,1415736676245962⟩)) else (bif Nat.ble r 328 then (bif Nat.ble r 327 then ⟨27304,10136,1307,1409617386345089⟩ else ⟨27387,10167,1311,1403464095822790⟩) else (bif Nat.ble r 329 then ⟨27471,10198,1315,1397231681123439⟩ else ⟨27554,10229,1319,1390964986627070⟩))) else (bif Nat.ble r 334 then (bif Nat.ble r 332 then (bif Nat.ble r 331 then ⟨27638,10260,1323,1384618061455075⟩ else ⟨27721,10291,1327,1378236578131334⟩) else (bif Nat.ble r 333 then ⟨27805,10322,1331,1371773748377465⟩ else ⟨27888,10353,1335,1365276082968562⟩)) else (bif Nat.ble r 336 then (bif Nat.ble r 335 then ⟨27972,10384,1339,1358695946088525⟩ else ⟨28055,10415,1343,1352080696932182⟩) else (bif Nat.ble r 337 then ⟨28139,10446,1347,1345381841946619⟩ else ⟨28222,10477,1351,1338647598976070⟩)))) else (bif Nat.ble r 346 then (bif Nat.ble r 342 then (bif Nat.ble r 340 then (bif Nat.ble r 339 then ⟨28306,10508,1355,1331828606470559⟩ else ⟨28389,10539,1359,1324973951214550⟩) else (bif Nat.ble r 341 then ⟨28473,10570,1363,1318033393339605⟩ else ⟨28556,10601,1367,1311056898922394⟩)) else (bif Nat.ble r 344 then (bif Nat.ble r 343 then ⟨28640,10632,1371,1303993339393465⟩ else ⟨28723,10663,1375,1296893570534822⟩) else (bif Nat.ble r 345 then ⟨28807,10694,1379,1289705564632295⟩ else ⟨28890,10725,1383,1282481077647502⟩))) else (bif Nat.ble r 350 then (bif Nat.ble r 348 then (bif Nat.ble r 347 then ⟨28974,10756,1387,1275167172216699⟩ else ⟨29057,10787,1391,1267816515016550⟩) else (bif Nat.ble r 349 then ⟨29141,10818,1395,1260375248467729⟩ else ⟨29224,10849,1399,1252896960558530⟩)) else (bif Nat.ble r 352 then (bif Nat.ble r 351 then ⟨29308,10880,1403,1245326862866885⟩ else ⟨29391,10911,1407,1237719475350454⟩) else (bif Nat.ble r 353 then ⟨29475,10942,1411,1230019068056115⟩ else ⟨29558,10973,1415,1222281104581310⟩)))))


def rectangleBlock11 (r : Nat) : Rect :=
  (bif Nat.ble r 370 then (bif Nat.ble r 362 then (bif Nat.ble r 358 then (bif Nat.ble r 356 then (bif Nat.ble r 355 then ⟨29642,11004,1419,1214448933810665⟩ else ⟨29725,11035,1423,1206579086901886⟩) else (bif Nat.ble r 357 then ⟨29809,11066,1427,1198614139088383⟩ else ⟨29892,11097,1431,1190611765653841⟩)) else (bif Nat.ble r 360 then (bif Nat.ble r 359 then ⟨29976,11128,1435,1182513787112835⟩ else ⟨30059,11159,1439,1174379008307720⟩) else (bif Nat.ble r 361 then ⟨30143,11190,1443,1166148502169503⟩ else ⟨30226,11221,1447,1157882218606690⟩))) else (bif Nat.ble r 366 then (bif Nat.ble r 364 then (bif Nat.ble r 363 then ⟨30310,11252,1451,1149520480031223⟩ else ⟨30393,11283,1455,1141124278377032⟩) else (bif Nat.ble r 365 then ⟨30477,11314,1459,1132633403528704⟩ else ⟨30560,11345,1463,1124109793027705⟩)) else (bif Nat.ble r 368 then (bif Nat.ble r 367 then ⟨30644,11376,1467,1115492542865272⟩ else ⟨30727,11407,1471,1106844655757938⟩) else (bif Nat.ble r 369 then ⟨30811,11438,1475,1098104645675192⟩ else ⟨30894,11469,1479,1089336460346480⟩)))) else (bif Nat.ble r 378 then (bif Nat.ble r 374 then (bif Nat.ble r 372 then (bif Nat.ble r 371 then ⟨30978,11500,1483,1080478129033227⟩ else ⟨31061,11531,1487,1071594210003342⟩) else (bif Nat.ble r 373 then ⟨31145,11562,1491,1062622619255301⟩ else ⟨31228,11593,1495,1053628580851913⟩)) else (bif Nat.ble r 376 then (bif Nat.ble r 375 then ⟨31312,11624,1499,1044549864434577⟩ else ⟨31395,11655,1503,1035451911599396⟩) else (bif Nat.ble r 377 then ⟨31479,11686,1507,1026272373070719⟩ else ⟨31562,11717,1511,1017077443211105⟩))) else (bif Nat.ble r 382 then (bif Nat.ble r 380 then (bif Nat.ble r 379 then ⟨31646,11748,1515,1007804790929042⟩ else ⟨31729,11779,1519,998520880821475⟩) else (bif Nat.ble r 381 then ⟨31051,11620,1714,988848015241838⟩ else ⟨31132,11650,1718,979490671170881⟩)) else (bif Nat.ble r 384 then (bif Nat.ble r 383 then ⟨31214,11681,1723,969583767020550⟩ else ⟨31295,11711,1727,960116359463102⟩) else (bif Nat.ble r 385 then ⟨31377,11742,1732,950095458841101⟩ else ⟨31458,11772,1736,940524590440309⟩)))))


def rectangleBlock12 (r : Nat) : Rect :=
  (bif Nat.ble r 402 then (bif Nat.ble r 394 then (bif Nat.ble r 390 then (bif Nat.ble r 388 then (bif Nat.ble r 387 then ⟨31540,11803,1741,930396423229405⟩ else ⟨30651,12027,1745,920521543405974⟩) else (bif Nat.ble r 389 then ⟨30730,12058,1750,910233516851859⟩ else ⟨30809,12089,1754,900180801648351⟩)) else (bif Nat.ble r 392 then (bif Nat.ble r 391 then ⟨30888,12120,1759,889769380997479⟩ else ⟨30967,12151,1763,879600608331360⟩) else (bif Nat.ble r 393 then ⟨31046,12182,1768,869071616272809⟩ else ⟨31125,12213,1772,858793155380316⟩))) else (bif Nat.ble r 398 then (bif Nat.ble r 396 then (bif Nat.ble r 395 then ⟨31204,12244,1777,848153659311829⟩ else ⟨31283,12275,1781,837771272964777⟩) else (bif Nat.ble r 397 then ⟨31362,12306,1786,827026869165742⟩ else ⟨31441,12337,1790,816549313468186⟩)) else (bif Nat.ble r 400 then (bif Nat.ble r 399 then ⟨31520,12368,1795,805708241994699⟩ else ⟨31599,12399,1799,795142630648210⟩) else (bif Nat.ble r 401 then ⟨31678,12430,1804,784214262939550⟩ else ⟨31757,12461,1808,773570165309943⟩)))) else (bif Nat.ble r 410 then (bif Nat.ble r 406 then (bif Nat.ble r 404 then (bif Nat.ble r 403 then ⟨31836,12492,1813,762561660512656⟩ else ⟨31915,12523,1817,751846873455434⟩) else (bif Nat.ble r 405 then ⟨31994,12554,1822,740766105844578⟩ else ⟨32073,12585,1826,729992079176564⟩)) else (bif Nat.ble r 408 then (bif Nat.ble r 407 then ⟨31135,12820,1831,718595780309898⟩ else ⟨31211,12851,1835,707532911790578⟩) else (bif Nat.ble r 409 then ⟨31288,12883,1840,695826538623342⟩ else ⟨31364,12914,1844,684676957413111⟩))) else (bif Nat.ble r 414 then (bif Nat.ble r 412 then (bif Nat.ble r 411 then ⟨31441,12946,1849,672882047890507⟩ else ⟨31517,12977,1853,661655361071819⟩) else (bif Nat.ble r 413 then ⟨31594,13009,1858,649779989511708⟩ else ⟨31670,13040,1862,638484229260980⟩)) else (bif Nat.ble r 416 then (bif Nat.ble r 415 then ⟨31747,13072,1867,626537581190973⟩ else ⟨31823,13103,1871,615181190154574⟩) else (bif Nat.ble r 417 then ⟨31900,13135,1876,603171787473302⟩ else ⟨31976,13166,1880,591765789569289⟩)))))


def rectangleBlock13 (r : Nat) : Rect :=
  (bif Nat.ble r 434 then (bif Nat.ble r 426 then (bif Nat.ble r 422 then (bif Nat.ble r 420 then (bif Nat.ble r 419 then ⟨32053,13198,1885,579700570750321⟩ else ⟨32129,13229,1889,568250123172912⟩) else (bif Nat.ble r 421 then ⟨31153,13471,1894,557492967422840⟩ else ⟨31227,13503,1898,545412480641724⟩)) else (bif Nat.ble r 424 then (bif Nat.ble r 423 then ⟨31301,13535,1903,532907105777708⟩ else ⟨31375,13567,1907,520755281534074⟩) else (bif Nat.ble r 425 then ⟨31449,13599,1912,508176336699318⟩ else ⟨31523,13631,1916,495961346989514⟩))) else (bif Nat.ble r 430 then (bif Nat.ble r 428 then (bif Nat.ble r 427 then ⟨31597,13663,1921,483316465251015⟩ else ⟨31671,13695,1925,471047435863944⟩) else (bif Nat.ble r 429 then ⟨31745,13727,1930,458347187540354⟩ else ⟨31819,13759,1934,446029995434667⟩)) else (bif Nat.ble r 432 then (bif Nat.ble r 431 then ⟨31893,13791,1939,433282534799829⟩ else ⟨31967,13823,1943,420927376811471⟩) else (bif Nat.ble r 433 then ⟨32041,13855,1948,408142334418226⟩ else ⟨32115,13887,1952,395758323734689⟩)))) else (bif Nat.ble r 442 then (bif Nat.ble r 438 then (bif Nat.ble r 436 then (bif Nat.ble r 435 then ⟨32160,13919,1957,384235450939034⟩ else ⟨32160,13920,1961,382314118590986⟩) else (bif Nat.ble r 437 then ⟨31463,13765,2184,369375244886119⟩ else ⟨31535,13796,2189,356250977974765⟩)) else (bif Nat.ble r 440 then (bif Nat.ble r 439 then ⟨31607,13828,2194,342847669871140⟩ else ⟨31679,13859,2199,329664036134990⟩) else (bif Nat.ble r 441 then ⟨31751,13891,2204,316204780943105⟩ else ⟨31823,13920,2209,303479657370720⟩))) else (bif Nat.ble r 446 then (bif Nat.ble r 444 then (bif Nat.ble r 443 then ⟨31895,13920,2214,298114741411035⟩ else ⟨31967,13920,2219,292786750701380⟩) else (bif Nat.ble r 445 then ⟨32039,13920,2224,287500681716632⟩ else ⟨32111,13920,2229,282252866480485⟩)) else (bif Nat.ble r 448 then (bif Nat.ble r 447 then ⟨31289,13856,2458,272886075809891⟩ else ⟨31359,13887,2463,259150677322582⟩) else (bif Nat.ble r 449 then ⟨31429,13918,2469,245108082084871⟩ else ⟨31499,13920,2474,239246508691566⟩)))))


def rectangleBlock14 (r : Nat) : Rect :=
  (bif Nat.ble r 466 then (bif Nat.ble r 458 then (bif Nat.ble r 454 then (bif Nat.ble r 452 then (bif Nat.ble r 451 then ⟨31569,13920,2480,233691618112829⟩ else ⟨31639,13920,2485,228442196973491⟩) else (bif Nat.ble r 453 then ⟨31709,13920,2491,222957992904486⟩ else ⟨31779,13920,2496,217779430931305⟩)) else (bif Nat.ble r 456 then (bif Nat.ble r 455 then ⟨32160,13877,2502,207983385974433⟩ else ⟨32160,13907,2507,198260323643428⟩) else (bif Nat.ble r 457 then ⟨32160,13920,2513,193003778702571⟩ else ⟨32160,13739,2747,190201255803114⟩))) else (bif Nat.ble r 462 then (bif Nat.ble r 460 then (bif Nat.ble r 459 then ⟨32160,13769,2753,180124667871935⟩ else ⟨32160,13799,2759,170016441964510⟩) else (bif Nat.ble r 461 then ⟨32160,13829,2765,159876595333812⟩ else ⟨32160,13859,2771,149705145459716⟩)) else (bif Nat.ble r 464 then (bif Nat.ble r 463 then ⟨32160,13889,2777,139502109904204⟩ else ⟨32160,13919,2783,129267506322075⟩) else (bif Nat.ble r 465 then ⟨32160,13920,2789,127732790380430⟩ else ⟨32160,13920,2795,126506337535555⟩)))) else (bif Nat.ble r 474 then (bif Nat.ble r 470 then (bif Nat.ble r 468 then (bif Nat.ble r 467 then ⟨32160,13920,2801,125287696439256⟩ else ⟨32160,13920,2807,124076843208980⟩) else (bif Nat.ble r 469 then ⟨32126,13835,3048,110427139980594⟩ else ⟨32160,13864,3054,98477471412875⟩)) else (bif Nat.ble r 472 then (bif Nat.ble r 471 then ⟨32160,13894,3061,87911364660230⟩ else ⟨32160,13920,3067,78737230489255⟩) else (bif Nat.ble r 473 then ⟨32160,13920,3074,77699700546323⟩ else ⟨32160,13920,3080,76817632356701⟩))) else (bif Nat.ble r 478 then (bif Nat.ble r 476 then (bif Nat.ble r 475 then ⟨32160,13920,3087,75796968824480⟩ else ⟨32160,13920,3093,74929300101383⟩) else (bif Nat.ble r 477 then ⟨32160,13920,3100,73925368887056⟩ else ⟨32160,13920,3106,73071984660755⟩)) else (bif Nat.ble r 480 then (bif Nat.ble r 479 then ⟨31853,13890,3352,71335914447357⟩ else ⟨31919,13919,3359,57089179491618⟩) else (bif Nat.ble r 481 then ⟨31986,13920,3366,52123447275277⟩ else ⟨32052,13920,3373,47592346284195⟩)))))


def rectangleBlock15 (r : Nat) : Rect :=
  (bif Nat.ble r 498 then (bif Nat.ble r 490 then (bif Nat.ble r 486 then (bif Nat.ble r 484 then (bif Nat.ble r 483 then ⟨32119,13920,3380,43045308405184⟩ else ⟨32160,13920,3387,40025072816855⟩) else (bif Nat.ble r 485 then ⟨32160,13920,3394,39363518136083⟩ else ⟨32160,13920,3401,38709268949771⟩)) else (bif Nat.ble r 488 then (bif Nat.ble r 487 then ⟨32160,13920,3408,38062285642375⟩ else ⟨32160,13920,3415,37422528609046⟩) else (bif Nat.ble r 489 then ⟨32160,13920,3422,36789958201823⟩ else ⟨32160,13920,3429,36164534783447⟩))) else (bif Nat.ble r 494 then (bif Nat.ble r 492 then (bif Nat.ble r 491 then ⟨32160,13920,3436,35546218673540⟩ else ⟨32160,13920,3443,34934970202433⟩) else (bif Nat.ble r 493 then ⟨32160,13920,3450,34330749657331⟩ else ⟨32160,13920,3457,33733517336155⟩)) else (bif Nat.ble r 496 then (bif Nat.ble r 495 then ⟨31927,13920,3712,30159307714865⟩ else ⟨31991,13920,3719,25966507922842⟩) else (bif Nat.ble r 497 then ⟨32160,13915,3727,17373033061965⟩ else ⟨32160,13920,3734,15266166618503⟩)))) else (bif Nat.ble r 506 then (bif Nat.ble r 502 then (bif Nat.ble r 500 then (bif Nat.ble r 499 then ⟨32160,13920,3742,14869577308703⟩ else ⟨32160,13920,3749,14528260591127⟩) else (bif Nat.ble r 501 then ⟨32160,13920,3757,14144643204655⟩ else ⟨32160,13920,3764,13814584120718⟩)) else (bif Nat.ble r 504 then (bif Nat.ble r 503 then ⟨32160,13920,3772,13443726513848⟩ else ⟨32160,13920,3779,13124739371597⟩) else (bif Nat.ble r 505 then ⟨32160,13920,3787,12766429218355⟩ else ⟨32160,13914,4047,6532525640563⟩))) else (bif Nat.ble r 510 then (bif Nat.ble r 508 then (bif Nat.ble r 507 then ⟨32160,13920,4055,4200006243446⟩ else ⟨32160,13920,4063,4034452106668⟩) else (bif Nat.ble r 509 then ⟨32160,13920,4071,3873400719506⟩ else ⟨32160,13920,4079,3716790653672⟩)) else (bif Nat.ble r 512 then (bif Nat.ble r 511 then ⟨32160,13920,4087,3564560453230⟩ else ⟨32160,13920,4095,3416648634596⟩) else (bif Nat.ble r 513 then ⟨32160,13920,4103,3272993686538⟩ else ⟨32160,13920,4111,3133534070176⟩)))))


def rectangleBlock16 (r : Nat) : Rect :=
  (bif Nat.ble r 519 then (bif Nat.ble r 516 then (bif Nat.ble r 515 then ⟨32160,13920,4119,2998208218982⟩ else ⟨32160,13920,4320,771557163211⟩) else (bif Nat.ble r 517 then ⟨32160,13920,4320,771557163211⟩ else (bif Nat.ble r 518 then ⟨32160,13920,4320,771557163211⟩ else ⟨32160,13920,4320,771557163211⟩))) else (bif Nat.ble r 522 then (bif Nat.ble r 520 then ⟨32160,13920,4320,771557163211⟩ else (bif Nat.ble r 521 then ⟨32160,13920,4320,771557163211⟩ else ⟨32160,13920,4320,771557163211⟩)) else (bif Nat.ble r 523 then ⟨32160,13920,4320,771557163211⟩ else (bif Nat.ble r 524 then ⟨32160,13920,4320,771557163211⟩ else ⟨32160,13920,4320,771557163211⟩))))


def rectangle (r : Nat) : Rect :=
  (bif Nat.ble r 258 then (bif Nat.ble r 130 then (bif Nat.ble r 66 then (bif Nat.ble r 34 then rectangleBlock0 r else rectangleBlock1 r) else (bif Nat.ble r 98 then rectangleBlock2 r else rectangleBlock3 r)) else (bif Nat.ble r 194 then (bif Nat.ble r 162 then rectangleBlock4 r else rectangleBlock5 r) else (bif Nat.ble r 226 then rectangleBlock6 r else rectangleBlock7 r))) else (bif Nat.ble r 386 then (bif Nat.ble r 322 then (bif Nat.ble r 290 then rectangleBlock8 r else rectangleBlock9 r) else (bif Nat.ble r 354 then rectangleBlock10 r else rectangleBlock11 r)) else (bif Nat.ble r 450 then (bif Nat.ble r 418 then rectangleBlock12 r else rectangleBlock13 r) else (bif Nat.ble r 482 then rectangleBlock14 r else (bif Nat.ble r 514 then rectangleBlock15 r else rectangleBlock16 r)))))


def groups0Block0 (g : Nat) : Nat :=
  (bif Nat.ble g 15 then (bif Nat.ble g 7 then (bif Nat.ble g 3 then (bif Nat.ble g 1 then (bif Nat.ble g 0 then 1911375196360935 else 1911540827932861) else (bif Nat.ble g 2 then 1911760732370315 else 1907821620153721)) else (bif Nat.ble g 5 then (bif Nat.ble g 4 then 1900927263990719 else 1894086961412421) else (bif Nat.ble g 6 then 1880769569726259 else 1867066879503873))) else (bif Nat.ble g 11 then (bif Nat.ble g 9 then (bif Nat.ble g 8 then 1853718928378855 else 1838712149324893) else (bif Nat.ble g 10 then 1825526468083467 else 1811281502438233)) else (bif Nat.ble g 13 then (bif Nat.ble g 12 then 1797225940386175 else 1784902957280805) else (bif Nat.ble g 14 then 1769817958093235 else 1756471133247777)))) else (bif Nat.ble g 23 then (bif Nat.ble g 19 then (bif Nat.ble g 17 then (bif Nat.ble g 16 then 1743603597056999 else 1729204792407293) else (bif Nat.ble g 18 then 1716515049630219 else 1702806981975161)) else (bif Nat.ble g 21 then (bif Nat.ble g 20 then 1689328442604159 else 1677452542807749) else (bif Nat.ble g 22 then 1662966535955379 else 1650155915702337))) else (bif Nat.ble g 27 then (bif Nat.ble g 25 then (bif Nat.ble g 24 then 1637761727815143 else 1623958732463517) else (bif Nat.ble g 26 then 1611758718534411 else 1598578254879129)) else (bif Nat.ble g 29 then (bif Nat.ble g 28 then 1585666018274047 else 1574231708315493) else (bif Nat.ble g 30 then 1560333172448179 else 1548050180686689)))))


def groups0Block1 (g : Nat) : Nat :=
  (bif Nat.ble g 37 then (bif Nat.ble g 34 then (bif Nat.ble g 32 then 1536122281550311 else (bif Nat.ble g 33 then 1522902930390589 else 1511186237512203)) else (bif Nat.ble g 35 then 1498524090944185 else (bif Nat.ble g 36 then 1486167217568767 else 1475169025417221))) else (bif Nat.ble g 40 then (bif Nat.ble g 38 then 1461846446262707 else (bif Nat.ble g 39 then 1450082308711041 else 1438613645850599)) else (bif Nat.ble g 41 then 1425965773776605 else (bif Nat.ble g 42 then 1414725795970827 else 1402572686655449))))


def groups0 (g : Nat) : Nat :=
  (bif Nat.ble g 31 then groups0Block0 g else groups0Block1 g)


def groups1Block0 (g : Nat) : Nat :=
  (bif Nat.ble g 15 then (bif Nat.ble g 7 then (bif Nat.ble g 3 then (bif Nat.ble g 1 then (bif Nat.ble g 0 then 1911381406785654 else 1911491328797716) else (bif Nat.ble g 2 then 1911526998369770 else 1908267914538144)) else (bif Nat.ble g 5 then (bif Nat.ble g 4 then 1902999696774910 else 1898104427374892) else (bif Nat.ble g 6 then 1888632279107730 else 1879486134234808))) else (bif Nat.ble g 11 then (bif Nat.ble g 9 then (bif Nat.ble g 8 then 1869731363441638 else 1856884344903716) else (bif Nat.ble g 10 then 1845174502756314 else 1831449670894288)) else (bif Nat.ble g 13 then (bif Nat.ble g 12 then 1817103915673230 else 1804741396544348) else (bif Nat.ble g 14 then 1789561283809218 else 1776008735681672)))) else (bif Nat.ble g 23 then (bif Nat.ble g 19 then (bif Nat.ble g 17 then (bif Nat.ble g 16 then 1763164854738998 else 1748447678909972) else (bif Nat.ble g 18 then 1735731116416298 else 1721999833994816)) else (bif Nat.ble g 21 then (bif Nat.ble g 20 then 1708145820881886 else 1696264984029516) else (bif Nat.ble g 22 then 1681674299829650 else 1668644719164536))) else (bif Nat.ble g 27 then (bif Nat.ble g 25 then (bif Nat.ble g 24 then 1656307483527046 else 1642164379267588) else (bif Nat.ble g 26 then 1629944383340538 else 1616758256580400)) else (bif Nat.ble g 29 then (bif Nat.ble g 28 then 1603447282825518 else 1592039757914428) else (bif Nat.ble g 30 then 1578029120329570 else 1565513891572328)))))


def groups1Block1 (g : Nat) : Nat :=
  (bif Nat.ble g 37 then (bif Nat.ble g 34 then (bif Nat.ble g 32 then 1553674250225590 else (bif Nat.ble g 33 then 1540096181643252 else 1528364407530954)) else (bif Nat.ble g 35 then 1515714048908832 else (bif Nat.ble g 36 then 1502937255323262 else 1491994679096108))) else (bif Nat.ble g 40 then (bif Nat.ble g 38 then 1478554479713586 else (bif Nat.ble g 39 then 1466545015621208 else 1455193744714502)) else (bif Nat.ble g 41 then 1442171629338596 else (bif Nat.ble g 42 then 1430919761743770 else 1418795563178768))))


def groups1 (g : Nat) : Nat :=
  (bif Nat.ble g 31 then groups1Block0 g else groups1Block1 g)


def groups2Block0 (g : Nat) : Nat :=
  (bif Nat.ble g 15 then (bif Nat.ble g 7 then (bif Nat.ble g 3 then (bif Nat.ble g 1 then (bif Nat.ble g 0 then 1911390094400310 else 1911534305543956) else (bif Nat.ble g 2 then 1911603529390250 else 1908986312710304)) else (bif Nat.ble g 5 then (bif Nat.ble g 4 then 1904701620784062 else 1900678857417772) else (bif Nat.ble g 6 then 1892887440385362 else 1885301130370744))) else (bif Nat.ble g 11 then (bif Nat.ble g 9 then (bif Nat.ble g 8 then 1877163900110502 else 1866437804505892) else (bif Nat.ble g 10 then 1856578614063770 else 1845003675125936)) else (bif Nat.ble g 13 then (bif Nat.ble g 12 then 1832685509163054 else 1821483628633660) else (bif Nat.ble g 14 then 1807428679633218 else 1794382435458760)))) else (bif Nat.ble g 23 then (bif Nat.ble g 19 then (bif Nat.ble g 17 then (bif Nat.ble g 16 then 1781576723293974 else 1766993119065652) else (bif Nat.ble g 18 then 1753984241505674 else 1739996160660416)) else (bif Nat.ble g 21 then (bif Nat.ble g 20 then 1725954975867294 else 1713611405260524) else (bif Nat.ble g 22 then 1698932072145362 else 1685664605611032))) else (bif Nat.ble g 27 then (bif Nat.ble g 25 then (bif Nat.ble g 24 then 1672930727188166 else 1658678919830148) else (bif Nat.ble g 26 then 1646147804759386 else 1632701023812016)) else (bif Nat.ble g 29 then (bif Nat.ble g 28 then 1619230287796366 else 1607388335071196) else (bif Nat.ble g 30 then 1593279582377122 else 1580558103653384)))))


def groups2Block1 (g : Nat) : Nat :=
  (bif Nat.ble g 37 then (bif Nat.ble g 34 then (bif Nat.ble g 32 then 1568336838934294 else (bif Nat.ble g 33 then 1554660085677428 else 1542640208857386)) else (bif Nat.ble g 35 then 1529735522674080 else (bif Nat.ble g 36 then 1516820829297630 else 1505470852113100))) else (bif Nat.ble g 40 then (bif Nat.ble g 38 then 1491933434340210 else (bif Nat.ble g 39 then 1479733004861944 else 1468025189078886)) else (bif Nat.ble g 41 then 1454914398239236 else (bif Nat.ble g 42 then 1443390634111226 else 1431028837558160))))


def groups2 (g : Nat) : Nat :=
  (bif Nat.ble g 31 then groups2Block0 g else groups2Block1 g)


def groups3Block0 (g : Nat) : Nat :=
  (bif Nat.ble g 15 then (bif Nat.ble g 7 then (bif Nat.ble g 3 then (bif Nat.ble g 1 then (bif Nat.ble g 0 then 1911377386482438 else 1911470859242836) else (bif Nat.ble g 2 then 1911489494643578 else 1907912340375968)) else (bif Nat.ble g 5 then (bif Nat.ble g 4 then 1902169376369166 else 1896887619705964) else (bif Nat.ble g 6 then 1886651997186466 else 1876899005423288))) else (bif Nat.ble g 11 then (bif Nat.ble g 9 then (bif Nat.ble g 8 then 1866631950049142 else 1853162669223780) else (bif Nat.ble g 10 then 1841227362306154 else 1827374393878960)) else (bif Nat.ble g 13 then (bif Nat.ble g 12 then 1813014746440574 else 1800726140561532) else (bif Nat.ble g 14 then 1785202731977874 else 1771665254517352)))) else (bif Nat.ble g 23 then (bif Nat.ble g 19 then (bif Nat.ble g 17 then (bif Nat.ble g 16 then 1758749402897542 else 1743794944955060) else (bif Nat.ble g 18 then 1731142359517338 else 1717182373555968)) else (bif Nat.ble g 21 then (bif Nat.ble g 20 then 1703241035017678 else 1691444486648684) else (bif Nat.ble g 22 then 1676528375295074 else 1663508893729368))) else (bif Nat.ble g 27 then (bif Nat.ble g 25 then (bif Nat.ble g 24 then 1651118009094102 else 1636756944825508) else (bif Nat.ble g 26 then 1624596932441450 else 1611204973864688)) else (bif Nat.ble g 29 then (bif Nat.ble g 28 then 1597804487620638 else 1586503556206684) else (bif Nat.ble g 30 then 1572191674709458 else 1559667339591752)))))


def groups3Block1 (g : Nat) : Nat :=
  (bif Nat.ble g 37 then (bif Nat.ble g 34 then (bif Nat.ble g 32 then 1547805105802022 else (bif Nat.ble g 33 then 1534007774806164 else 1522343891934778)) else (bif Nat.ble g 35 then 1509523809496288 else (bif Nat.ble g 36 then 1496634284561006 else 1485832529547084))) else (bif Nat.ble g 40 then (bif Nat.ble g 38 then 1472097278092962 else (bif Nat.ble g 39 then 1460069581313080 else 1448739682229878)) else (bif Nat.ble g 41 then 1435476233002628 else (bif Nat.ble g 42 then 1424312036102922 else 1412051409480048))))


def groups3 (g : Nat) : Nat :=
  (bif Nat.ble g 31 then groups3Block0 g else groups3Block1 g)


def groupFee (bi g : Nat) : Nat := (bif Nat.ble bi 1 then (bif Nat.ble bi 0 then groups0 g else groups1 g) else (bif Nat.ble bi 2 then groups2 g else groups3 g))

def fee (bi r : Nat) := min (rectangle r).fee (groupFee bi ((r-3)/12))
def rangeCheck (p : Nat → Bool) : Nat → Nat → Bool
  | 0,_ => true
  | n+1,i => p i && rangeCheck p n (i+1)
def rangeBill (p : Nat → Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,i => p i + rangeBill p n (i+1)

theorem rangeCheck_ok {p : Nat → Bool} {n i d : Nat} (h : rangeCheck p n i = true)
    (hl : i ≤ d) (hh : d < i+n) : p d = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [rangeCheck,Bool.and_eq_true] at h
    by_cases he : d = i
    · exact he ▸ h.1
    · exact ih h.2 (by omega) (by omega)

theorem rangeBill_eq (p : Nat → Nat) (n i : Nat) :
    rangeBill p n i = ∑ d ∈ Finset.Ico i (i+n), p d := by
  induction n generalizing i with
  | zero => simp [rangeBill]
  | succ n ih =>
    rw [rangeBill,ih,show i+(n+1)=i+1+n by omega]
    rw [← Finset.sum_Ico_consecutive (f:=p) (show i ≤ i+1 by omega) (show i+1 ≤ i+1+n by omega)]
    simp
theorem rectangle_valid_3 : rangeCheck (fun r => rectOK r (rectangle r)) 16 3 = true := by decide +kernel

theorem rectangle_valid_19 : rangeCheck (fun r => rectOK r (rectangle r)) 16 19 = true := by decide +kernel

theorem rectangle_valid_35 : rangeCheck (fun r => rectOK r (rectangle r)) 16 35 = true := by decide +kernel

theorem rectangle_valid_51 : rangeCheck (fun r => rectOK r (rectangle r)) 16 51 = true := by decide +kernel

theorem rectangle_valid_67 : rangeCheck (fun r => rectOK r (rectangle r)) 16 67 = true := by decide +kernel

theorem rectangle_valid_83 : rangeCheck (fun r => rectOK r (rectangle r)) 16 83 = true := by decide +kernel

theorem rectangle_valid_99 : rangeCheck (fun r => rectOK r (rectangle r)) 16 99 = true := by decide +kernel

theorem rectangle_valid_115 : rangeCheck (fun r => rectOK r (rectangle r)) 16 115 = true := by decide +kernel

theorem rectangle_valid_131 : rangeCheck (fun r => rectOK r (rectangle r)) 16 131 = true := by decide +kernel

theorem rectangle_valid_147 : rangeCheck (fun r => rectOK r (rectangle r)) 16 147 = true := by decide +kernel

theorem rectangle_valid_163 : rangeCheck (fun r => rectOK r (rectangle r)) 16 163 = true := by decide +kernel

theorem rectangle_valid_179 : rangeCheck (fun r => rectOK r (rectangle r)) 16 179 = true := by decide +kernel

theorem rectangle_valid_195 : rangeCheck (fun r => rectOK r (rectangle r)) 16 195 = true := by decide +kernel

theorem rectangle_valid_211 : rangeCheck (fun r => rectOK r (rectangle r)) 16 211 = true := by decide +kernel

theorem rectangle_valid_227 : rangeCheck (fun r => rectOK r (rectangle r)) 16 227 = true := by decide +kernel

theorem rectangle_valid_243 : rangeCheck (fun r => rectOK r (rectangle r)) 16 243 = true := by decide +kernel

theorem rectangle_valid_259 : rangeCheck (fun r => rectOK r (rectangle r)) 16 259 = true := by decide +kernel

theorem rectangle_valid_275 : rangeCheck (fun r => rectOK r (rectangle r)) 16 275 = true := by decide +kernel

theorem rectangle_valid_291 : rangeCheck (fun r => rectOK r (rectangle r)) 16 291 = true := by decide +kernel

theorem rectangle_valid_307 : rangeCheck (fun r => rectOK r (rectangle r)) 16 307 = true := by decide +kernel

theorem rectangle_valid_323 : rangeCheck (fun r => rectOK r (rectangle r)) 16 323 = true := by decide +kernel

theorem rectangle_valid_339 : rangeCheck (fun r => rectOK r (rectangle r)) 16 339 = true := by decide +kernel

theorem rectangle_valid_355 : rangeCheck (fun r => rectOK r (rectangle r)) 16 355 = true := by decide +kernel

theorem rectangle_valid_371 : rangeCheck (fun r => rectOK r (rectangle r)) 16 371 = true := by decide +kernel

theorem rectangle_valid_387 : rangeCheck (fun r => rectOK r (rectangle r)) 16 387 = true := by decide +kernel

theorem rectangle_valid_403 : rangeCheck (fun r => rectOK r (rectangle r)) 16 403 = true := by decide +kernel

theorem rectangle_valid_419 : rangeCheck (fun r => rectOK r (rectangle r)) 16 419 = true := by decide +kernel

theorem rectangle_valid_435 : rangeCheck (fun r => rectOK r (rectangle r)) 16 435 = true := by decide +kernel

theorem rectangle_valid_451 : rangeCheck (fun r => rectOK r (rectangle r)) 16 451 = true := by decide +kernel

theorem rectangle_valid_467 : rangeCheck (fun r => rectOK r (rectangle r)) 16 467 = true := by decide +kernel

theorem rectangle_valid_483 : rangeCheck (fun r => rectOK r (rectangle r)) 16 483 = true := by decide +kernel

theorem rectangle_valid_499 : rangeCheck (fun r => rectOK r (rectangle r)) 16 499 = true := by decide +kernel

theorem rectangle_valid_515 : rangeCheck (fun r => rectOK r (rectangle r)) 11 515 = true := by decide +kernel

theorem rectangle_valid (x : Nat) (hl : 3 ≤ x) (hh : x ≤ 525) : (fun r => rectOK r (rectangle r)) x = true := by

  by_cases h3 : x < 19
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_3 (by omega) (by omega)

  by_cases h19 : x < 35
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_19 (by omega) (by omega)

  by_cases h35 : x < 51
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_35 (by omega) (by omega)

  by_cases h51 : x < 67
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_51 (by omega) (by omega)

  by_cases h67 : x < 83
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_67 (by omega) (by omega)

  by_cases h83 : x < 99
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_83 (by omega) (by omega)

  by_cases h99 : x < 115
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_99 (by omega) (by omega)

  by_cases h115 : x < 131
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_115 (by omega) (by omega)

  by_cases h131 : x < 147
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_131 (by omega) (by omega)

  by_cases h147 : x < 163
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_147 (by omega) (by omega)

  by_cases h163 : x < 179
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_163 (by omega) (by omega)

  by_cases h179 : x < 195
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_179 (by omega) (by omega)

  by_cases h195 : x < 211
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_195 (by omega) (by omega)

  by_cases h211 : x < 227
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_211 (by omega) (by omega)

  by_cases h227 : x < 243
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_227 (by omega) (by omega)

  by_cases h243 : x < 259
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_243 (by omega) (by omega)

  by_cases h259 : x < 275
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_259 (by omega) (by omega)

  by_cases h275 : x < 291
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_275 (by omega) (by omega)

  by_cases h291 : x < 307
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_291 (by omega) (by omega)

  by_cases h307 : x < 323
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_307 (by omega) (by omega)

  by_cases h323 : x < 339
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_323 (by omega) (by omega)

  by_cases h339 : x < 355
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_339 (by omega) (by omega)

  by_cases h355 : x < 371
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_355 (by omega) (by omega)

  by_cases h371 : x < 387
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_371 (by omega) (by omega)

  by_cases h387 : x < 403
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_387 (by omega) (by omega)

  by_cases h403 : x < 419
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_403 (by omega) (by omega)

  by_cases h419 : x < 435
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_419 (by omega) (by omega)

  by_cases h435 : x < 451
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_435 (by omega) (by omega)

  by_cases h451 : x < 467
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_451 (by omega) (by omega)

  by_cases h467 : x < 483
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_467 (by omega) (by omega)

  by_cases h483 : x < 499
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_483 (by omega) (by omega)

  by_cases h499 : x < 515
  · exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_499 (by omega) (by omega)

  exact rangeCheck_ok (p := fun r => rectOK r (rectangle r)) (d := x) rectangle_valid_515 (by omega) (by omega)

theorem groups_valid0_0 : rangeCheck (fun g => decide (groupBound 0 g ≤ groupFee 0 g)) 8 0 = true := by decide +kernel

theorem groups_valid0_8 : rangeCheck (fun g => decide (groupBound 0 g ≤ groupFee 0 g)) 8 8 = true := by decide +kernel

theorem groups_valid0_16 : rangeCheck (fun g => decide (groupBound 0 g ≤ groupFee 0 g)) 8 16 = true := by decide +kernel

theorem groups_valid0_24 : rangeCheck (fun g => decide (groupBound 0 g ≤ groupFee 0 g)) 8 24 = true := by decide +kernel

theorem groups_valid0_32 : rangeCheck (fun g => decide (groupBound 0 g ≤ groupFee 0 g)) 8 32 = true := by decide +kernel

theorem groups_valid0_40 : rangeCheck (fun g => decide (groupBound 0 g ≤ groupFee 0 g)) 4 40 = true := by decide +kernel

theorem groups_valid0 (x : Nat) (hl : 0 ≤ x) (hh : x ≤ 43) : (fun g => decide (groupBound 0 g ≤ groupFee 0 g)) x = true := by

  by_cases h0 : x < 8
  · exact rangeCheck_ok (p := fun g => decide (groupBound 0 g ≤ groupFee 0 g)) (d := x) groups_valid0_0 (by omega) (by omega)

  by_cases h8 : x < 16
  · exact rangeCheck_ok (p := fun g => decide (groupBound 0 g ≤ groupFee 0 g)) (d := x) groups_valid0_8 (by omega) (by omega)

  by_cases h16 : x < 24
  · exact rangeCheck_ok (p := fun g => decide (groupBound 0 g ≤ groupFee 0 g)) (d := x) groups_valid0_16 (by omega) (by omega)

  by_cases h24 : x < 32
  · exact rangeCheck_ok (p := fun g => decide (groupBound 0 g ≤ groupFee 0 g)) (d := x) groups_valid0_24 (by omega) (by omega)

  by_cases h32 : x < 40
  · exact rangeCheck_ok (p := fun g => decide (groupBound 0 g ≤ groupFee 0 g)) (d := x) groups_valid0_32 (by omega) (by omega)

  exact rangeCheck_ok (p := fun g => decide (groupBound 0 g ≤ groupFee 0 g)) (d := x) groups_valid0_40 (by omega) (by omega)

theorem groups_valid1_0 : rangeCheck (fun g => decide (groupBound 1 g ≤ groupFee 1 g)) 8 0 = true := by decide +kernel

theorem groups_valid1_8 : rangeCheck (fun g => decide (groupBound 1 g ≤ groupFee 1 g)) 8 8 = true := by decide +kernel

theorem groups_valid1_16 : rangeCheck (fun g => decide (groupBound 1 g ≤ groupFee 1 g)) 8 16 = true := by decide +kernel

theorem groups_valid1_24 : rangeCheck (fun g => decide (groupBound 1 g ≤ groupFee 1 g)) 8 24 = true := by decide +kernel

theorem groups_valid1_32 : rangeCheck (fun g => decide (groupBound 1 g ≤ groupFee 1 g)) 8 32 = true := by decide +kernel

theorem groups_valid1_40 : rangeCheck (fun g => decide (groupBound 1 g ≤ groupFee 1 g)) 4 40 = true := by decide +kernel

theorem groups_valid1 (x : Nat) (hl : 0 ≤ x) (hh : x ≤ 43) : (fun g => decide (groupBound 1 g ≤ groupFee 1 g)) x = true := by

  by_cases h0 : x < 8
  · exact rangeCheck_ok (p := fun g => decide (groupBound 1 g ≤ groupFee 1 g)) (d := x) groups_valid1_0 (by omega) (by omega)

  by_cases h8 : x < 16
  · exact rangeCheck_ok (p := fun g => decide (groupBound 1 g ≤ groupFee 1 g)) (d := x) groups_valid1_8 (by omega) (by omega)

  by_cases h16 : x < 24
  · exact rangeCheck_ok (p := fun g => decide (groupBound 1 g ≤ groupFee 1 g)) (d := x) groups_valid1_16 (by omega) (by omega)

  by_cases h24 : x < 32
  · exact rangeCheck_ok (p := fun g => decide (groupBound 1 g ≤ groupFee 1 g)) (d := x) groups_valid1_24 (by omega) (by omega)

  by_cases h32 : x < 40
  · exact rangeCheck_ok (p := fun g => decide (groupBound 1 g ≤ groupFee 1 g)) (d := x) groups_valid1_32 (by omega) (by omega)

  exact rangeCheck_ok (p := fun g => decide (groupBound 1 g ≤ groupFee 1 g)) (d := x) groups_valid1_40 (by omega) (by omega)

theorem groups_valid2_0 : rangeCheck (fun g => decide (groupBound 2 g ≤ groupFee 2 g)) 8 0 = true := by decide +kernel

theorem groups_valid2_8 : rangeCheck (fun g => decide (groupBound 2 g ≤ groupFee 2 g)) 8 8 = true := by decide +kernel

theorem groups_valid2_16 : rangeCheck (fun g => decide (groupBound 2 g ≤ groupFee 2 g)) 8 16 = true := by decide +kernel

theorem groups_valid2_24 : rangeCheck (fun g => decide (groupBound 2 g ≤ groupFee 2 g)) 8 24 = true := by decide +kernel

theorem groups_valid2_32 : rangeCheck (fun g => decide (groupBound 2 g ≤ groupFee 2 g)) 8 32 = true := by decide +kernel

theorem groups_valid2_40 : rangeCheck (fun g => decide (groupBound 2 g ≤ groupFee 2 g)) 4 40 = true := by decide +kernel

theorem groups_valid2 (x : Nat) (hl : 0 ≤ x) (hh : x ≤ 43) : (fun g => decide (groupBound 2 g ≤ groupFee 2 g)) x = true := by

  by_cases h0 : x < 8
  · exact rangeCheck_ok (p := fun g => decide (groupBound 2 g ≤ groupFee 2 g)) (d := x) groups_valid2_0 (by omega) (by omega)

  by_cases h8 : x < 16
  · exact rangeCheck_ok (p := fun g => decide (groupBound 2 g ≤ groupFee 2 g)) (d := x) groups_valid2_8 (by omega) (by omega)

  by_cases h16 : x < 24
  · exact rangeCheck_ok (p := fun g => decide (groupBound 2 g ≤ groupFee 2 g)) (d := x) groups_valid2_16 (by omega) (by omega)

  by_cases h24 : x < 32
  · exact rangeCheck_ok (p := fun g => decide (groupBound 2 g ≤ groupFee 2 g)) (d := x) groups_valid2_24 (by omega) (by omega)

  by_cases h32 : x < 40
  · exact rangeCheck_ok (p := fun g => decide (groupBound 2 g ≤ groupFee 2 g)) (d := x) groups_valid2_32 (by omega) (by omega)

  exact rangeCheck_ok (p := fun g => decide (groupBound 2 g ≤ groupFee 2 g)) (d := x) groups_valid2_40 (by omega) (by omega)

theorem groups_valid3_0 : rangeCheck (fun g => decide (groupBound 3 g ≤ groupFee 3 g)) 8 0 = true := by decide +kernel

theorem groups_valid3_8 : rangeCheck (fun g => decide (groupBound 3 g ≤ groupFee 3 g)) 8 8 = true := by decide +kernel

theorem groups_valid3_16 : rangeCheck (fun g => decide (groupBound 3 g ≤ groupFee 3 g)) 8 16 = true := by decide +kernel

theorem groups_valid3_24 : rangeCheck (fun g => decide (groupBound 3 g ≤ groupFee 3 g)) 8 24 = true := by decide +kernel

theorem groups_valid3_32 : rangeCheck (fun g => decide (groupBound 3 g ≤ groupFee 3 g)) 8 32 = true := by decide +kernel

theorem groups_valid3_40 : rangeCheck (fun g => decide (groupBound 3 g ≤ groupFee 3 g)) 4 40 = true := by decide +kernel

theorem groups_valid3 (x : Nat) (hl : 0 ≤ x) (hh : x ≤ 43) : (fun g => decide (groupBound 3 g ≤ groupFee 3 g)) x = true := by

  by_cases h0 : x < 8
  · exact rangeCheck_ok (p := fun g => decide (groupBound 3 g ≤ groupFee 3 g)) (d := x) groups_valid3_0 (by omega) (by omega)

  by_cases h8 : x < 16
  · exact rangeCheck_ok (p := fun g => decide (groupBound 3 g ≤ groupFee 3 g)) (d := x) groups_valid3_8 (by omega) (by omega)

  by_cases h16 : x < 24
  · exact rangeCheck_ok (p := fun g => decide (groupBound 3 g ≤ groupFee 3 g)) (d := x) groups_valid3_16 (by omega) (by omega)

  by_cases h24 : x < 32
  · exact rangeCheck_ok (p := fun g => decide (groupBound 3 g ≤ groupFee 3 g)) (d := x) groups_valid3_24 (by omega) (by omega)

  by_cases h32 : x < 40
  · exact rangeCheck_ok (p := fun g => decide (groupBound 3 g ≤ groupFee 3 g)) (d := x) groups_valid3_32 (by omega) (by omega)

  exact rangeCheck_ok (p := fun g => decide (groupBound 3 g ≤ groupFee 3 g)) (d := x) groups_valid3_40 (by omega) (by omega)

theorem sum_bin0 : rangeBill (fee 0) 523 3 = 686109301266230825 := by decide +kernel

theorem sum_bin1 : rangeBill (fee 1) 523 3 = 689735829735644405 := by decide +kernel

theorem sum_bin2 : rangeBill (fee 2) 523 3 = 692472772713049346 := by decide +kernel

theorem sum_bin3 : rangeBill (fee 3) 523 3 = 688923084062212249 := by decide +kernel

end Koala6977.Low.Kill
namespace Koala6977.Low.Kill
set_option maxRecDepth 10000
open Finset MvPolynomial
open Koala6977.Low.Bank Koala6977.Low.Last Koala6977.Low.Flag
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Row4Bank24000 (jetColumns24000 jetExponents24000 jetExponents24000_finite)
namespace Native
open Koala6978.Jet4.Subcase2bCertBase24k
theorem prefix_tail_bound {r : Nat} (hr : 1 ≤ r) (hr' : r ≤ 4321) :
    (∑ t ∈ Ico r 4321, fullSlice t) ≤
    1911342284634230 - Koala6977.Low.Kill.ambCount24000_lb32 32160 13920 (r-1) := by
  rw [Ico_full_complement hr']
  apply Nat.sub_le_sub_left
  change Koala6978.Jet4.Subcase2bCertBase24k.ambCount24000_lb32 32160 13920 (r-1) ≤ _
  refine (ambCount24000_lb32_le _ _ _).trans ?_
  unfold ambCount24000
  apply card_le_card
  intro n hn
  obtain ⟨hn,hf⟩ := mem_filter.mp hn
  apply mem_filter.mpr ⟨hn,?_⟩
  simp only [fitsBox24000,decide_eq_true_eq] at hf
  omega
end Native

theorem choose_bin {b j : Nat} (hjb : j ≤ 2*b) (hw : 535 ≤ b+5*j) :
    ∃ bi : Fin 4, binB bi ≤ b ∧ binJ bi ≤ j := by
  by_cases h0 : j < 32
  · exact ⟨0,by change 380 ≤ b; omega,by change 0 ≤ j; omega⟩
  by_cases h1 : j < 64
  · exact ⟨1,by change 220 ≤ b; omega,by change 32 ≤ j; omega⟩
  by_cases h2 : j < 96
  · exact ⟨2,by change 60 ≤ b; omega,by change 64 ≤ j; omega⟩
  exact ⟨3,by change 48 ≤ b; omega,by change 96 ≤ j; omega⟩

theorem group_valid (bi : Fin 4) (g : Nat) (hg : g ≤ 43) : groupBound bi g ≤ groupFee bi g := by
  fin_cases bi
  · exact of_decide_eq_true (groups_valid0 _ (Nat.zero_le _) hg)
  · exact of_decide_eq_true (groups_valid1 _ (Nat.zero_le _) hg)
  · exact of_decide_eq_true (groups_valid2 _ (Nat.zero_le _) hg)
  · exact of_decide_eq_true (groups_valid3 _ (Nat.zero_le _) hg)

theorem group_finrank {k : Type*} [Field k] (g : Nat) (hg : g ≤ 43) (bi : Fin 4)
    (V : Submodule k (Row k)) (hV : V ≤ restrictSupport k jetExponents24000)
    (a : Coeff k) (ha : a ≠ 0) (hb : binB bi ≤ a.weightedTotalDegree wB)
    (hj : binJ bi ≤ a.weightedTotalDegree wJ)
    (hdiv : ∀ f ∈ V, f ≠ 0 → a^(baseOrder g-f.degreeOf 3) ∣ (pres f).leadingCoeff) :
    Module.finrank k V ≤ groupFee bi g := by
  have hcard := rank_bound V (fun f hf => (mem_restrictSupport_iff k).mp (hV hf)) a ha
    (baseOrder g) (binB bi) (binJ bi) hb hj hdiv (fun _ => false)
  change Module.finrank k V ≤ ∑ t : Fin 4321, projCol (binB bi) (binJ bi) (baseOrder g) t at hcard
  have h1 : 1 ≤ baseOrder g := by unfold baseOrder;omega
  have h2 : baseOrder g ≤ 4321 := by unfold baseOrder;omega
  exact hcard.trans ((projected_count h2 (Native.prefix_tail_bound h1 h2) 32
    ((baseOrder g+31)/32) (by decide) (by omega)).trans (group_valid bi g hg))

/-- Split an antitone order-rank ledger into the first 523 priced orders
and the zero tail. Projection uses only the first order in each block. -/
theorem ledger_of_bounds (rank : Nat → Nat) (N : Nat) (hN : 526 ≤ N)
    (hanti : ∀ x y, 3 ≤ x → x ≤ y → y ≤ N → rank y ≤ rank x)
    (bi : Fin 4)
    (hr : ∀ r, 3 ≤ r → r ≤ 525 → rank r ≤ (rectangle r).fee)
    (hg : ∀ g, g ≤ 43 → rank (baseOrder g) ≤ groupFee bi g)
    (hz : ∀ r, 526 ≤ r → r ≤ N → rank r = 0) :
    (∑ r ∈ Icc 3 N, rank r) ≤ 692472772713049346 := by
  have hp (r : Nat) (hl : 3 ≤ r) (hh : r ≤ 525) : rank r ≤ fee bi r := by
    apply le_min (hr r hl hh)
    let g := (r-3)/12
    have h0 : baseOrder g ≤ r := by dsimp [g,baseOrder]; omega
    exact (hanti _ _ (by unfold baseOrder;omega) h0 (by omega)).trans (hg g (by dsimp [g];omega))
  have hid : Icc 3 N = Ico 3 (N+1) := by ext; simp
  rw [hid,← sum_Ico_consecutive (f:=rank) (show 3 ≤ 526 by decide) (by omega : 526 ≤ N+1)]
  have hzero : (∑ r ∈ Ico 526 (N+1), rank r) = 0 :=
    sum_eq_zero fun i hi => hz i (mem_Ico.mp hi).1 (by have := (mem_Ico.mp hi).2;omega)
  rw [hzero,add_zero]
  refine (sum_le_sum (g:=fee bi) (fun i hi => hp i (mem_Ico.mp hi).1 (by have := (mem_Ico.mp hi).2;omega))).trans ?_
  have hbill : (∑ r ∈ Ico 3 526, fee bi r) = rangeBill (fee bi) 523 3 := (rangeBill_eq (fee bi) 523 3).symm
  refine hbill.le.trans ?_
  fin_cases bi
  · exact sum_bin0.le.trans (by decide)
  · exact sum_bin1.le.trans (by decide)
  · exact sum_bin2.le
  · exact sum_bin3.le.trans (by decide)

theorem rectangle_finrank {k ι : Type*} [Field k] [CharP k K1.p]
    (U : Finset ι) (P : ι → Ideal (Row k)) (hP : ∀ i ∈ U, (P i).IsPrime)
    (hh : ∀ i ∈ U, (P i).height ≤ 2) (V : Submodule k (Row k))
    (hV : V ≤ restrictSupport k jetExponents24000) {r : Nat} (hl : 3 ≤ r) (hu : r ≤ 525)
    (hvan : ∀ f ∈ V, ∀ i (hi : i ∈ U), @MemSymbolicPower 4 k _ (P i) (hP i hi) r f)
    (hmin : ∀ g : Row k, g ≠ 0 → (∀ i ∈ U, g ∈ P i) → 535 ≤ linWeight 1 5 9 (shape4 g)) :
    Module.finrank k V ≤ (rectangle r).fee := by
  have hc := rectangle_valid r hl hu
  simp only [rectOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact (rect_rank U P hP hh V hV (by omega) hvan _ _ _ _ hc.1 hmin).trans hc.2

end Koala6977.Low.Kill
namespace Koala6977.Low.Kill
open Finset MvPolynomial Koala6977.Low.Last Koala6977.Low.Bank
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bSound
open Koala6978.Jet4.Row4Bank24000 (jetColumns24000 jetColumns24000_card jetExponents24000 jetExponents24000_finite)
noncomputable abbrev jet (k : Type*) [Field k] := restrictSupport k jetExponents24000

theorem jet_finite (k : Type*) [Field k] : Module.Finite k (jet k) :=
  restrictSupport_finite jetExponents24000_finite

theorem jet_dim (k : Type*) [Field k] : Module.finrank k (jet k) = 1911342284634230 := by
  have he : (jetColumns24000 : Set E4) = jetExponents24000 := jetExponents24000_finite.coe_toFinset
  rw [jet,← he,finrank_restrictSupport_finset,jetColumns24000_card]

theorem deg3_small {k : Type*} [Field k] {f : Row k} (h : f ∈ jet k) : f.degreeOf 3 < K1.p := by
  rw [degreeOf_eq_sup]
  have hT : f.support.sup (fun n => n 3) ≤ 4320 := Finset.sup_le fun n hn => ((mem_restrictSupport_iff k).mp h hn).2.2.1
  exact lt_of_le_of_lt hT (by decide)

noncomputable abbrev space {k ι : Type*} [Field k] (T : Finset ι) (P : ι → Ideal (Row k))
    (hP : ∀ i ∈ T, (P i).IsPrime) (r : Nat) := jet k ⊓ symPowSubmodule T P hP r

theorem space_anti {k ι : Type*} [Field k] (T : Finset ι) (P : ι → Ideal (Row k))
    (hP : ∀ i ∈ T, (P i).IsPrime) : Antitone (fun r => Module.finrank k (space T P hP r)) := by
  let := jet_finite k
  intro x y hxy
  apply Submodule.finrank_mono (inf_le_inf_left _ ?_)
  intro f hf i hi
  have h := hf i hi
  unfold MemSymbolicPower at h ⊢
  exact Ideal.pow_le_pow_right hxy h

theorem nonzero_divisor_bin {k ι : Type*} [Field k] (T : Finset ι) (P : ι → Ideal (Row k))
    (hmin : ∀ g : Row k, g ≠ 0 → (∀ i ∈ T, g ∈ P i) → 535 ≤ linWeight 1 5 9 (shape4 g))
    (a : Coeff k) (ha : a ≠ 0) (hmem : ∀ i ∈ T, incl a ∈ P i) :
    ∃ bi : Fin 4, binB bi ≤ a.weightedTotalDegree wB ∧ binJ bi ≤ a.weightedTotalDegree wJ := by
  have hne : incl a ≠ 0 := fun h => ha (by simpa using congrArg pres h)
  have hw := hmin _ hne hmem
  have hj := shape4_j_le_two_b_add_t (incl a)
  have ht : (shape4 (incl a)).t = 0 := incl_last a
  have hshape := Koala6977.Low.Projection.incl_bj a
  unfold linWeight at hw
  rw [hshape.1,hshape.2,ht] at hw hj
  apply choose_bin (b:=a.weightedTotalDegree wB) (j:=a.weightedTotalDegree wJ)
  · simpa only [Nat.add_zero] using hj
  · simpa only [one_mul,Nat.mul_zero,Nat.add_zero] using hw

/-- The geometric alternative includes the exceptional case in which a
zero contraction forces every nonzero row to have last degree at least r. -/
theorem all_orders {k ι : Type*} [Field k] [CharP k K1.p]
    (T : Finset ι) (P : ι → Ideal (Row k)) (hP : ∀ i ∈ T, (P i).IsPrime)
    (hh : ∀ i ∈ T, (P i).height ≤ 2)
    (hmin : ∀ g : Row k, g ≠ 0 → (∀ i ∈ T, g ∈ P i) → 535 ≤ linWeight 1 5 9 (shape4 g))
    (hproj : (∀ (f : Row k), f ≠ 0 → f.degreeOf 3 < K1.p → ∀ r,
      f ∈ symPowSubmodule T P hP r → r ≤ f.degreeOf 3) ∨
      ∃ a : Coeff k, a ≠ 0 ∧ (∀ i ∈ T, incl a ∈ P i) ∧
        ∀ (f : Row k), f ≠ 0 → f.degreeOf 3 < K1.p → ∀ r,
        f ∈ symPowSubmodule T P hP r → a^(r-f.degreeOf 3) ∣ (pres f).leadingCoeff)
    (N : Nat) (hN : 526 ≤ N) :
    (∑ r ∈ Icc 1 N, Module.finrank k (space T P hP r)) < 697598338040624532 := by
  classical
  let V := space T P hP
  let d := fun r => Module.finrank k (V r)
  let := jet_finite k
  have hgroups : ∃ bi : Fin 4, ∀ g, g ≤ 43 → d (baseOrder g) ≤ groupFee bi g := by
    rcases hproj with hall | ⟨a,ha,hm,hd⟩
    · let a : Coeff k := monomial (Finsupp.single (0 : Fin 3) 380) (1 : k)
      have ha : a ≠ 0 := by simp [a]
      have hb : binB 0 ≤ a.weightedTotalDegree wB := by
        change 380 ≤ _
        simp [a,weightedTotalDegree,support_monomial,wB,Finsupp.weight_single,smul_eq_mul]
      refine ⟨0,fun g hg => group_finrank g hg 0 _ inf_le_left a ha hb (Nat.zero_le _) ?_⟩
      intro f hf hf0
      rw [Nat.sub_eq_zero_of_le (hall f hf0 (deg3_small hf.1) _ hf.2),pow_zero]
      exact one_dvd _
    · obtain ⟨bi,hb,hj⟩ := nonzero_divisor_bin T P hmin a ha hm
      exact ⟨bi,fun g hg => group_finrank g hg bi _ inf_le_left a ha hb hj
        (fun f hf hf0 => hd f hf0 (deg3_small hf.1) _ hf.2)⟩
  obtain ⟨bi,hg⟩ := hgroups
  have hsum := ledger_of_bounds d N hN (fun _ _ _ h _ => space_anti T P hP h) bi
    (fun r hl hu => rectangle_finrank T P hP hh _ inf_le_left hl hu (fun _ hf => hf.2) hmin)
    hg (fun r hr _ => Koala6977.Low.Flag.rank_zero_of_weight T P hP hh _ inf_le_left hr
      (fun _ hf => hf.2) hmin)
  have h1 (r) : d r ≤ 1911342284634230 := (Submodule.finrank_mono (show V r ≤ jet k from inf_le_left)).trans (jet_dim k).le
  have hsplit : Icc 1 N = {1,2} ∪ Icc 3 N := by ext i; simp;omega
  have hdis : Disjoint ({1,2} : Finset Nat) (Icc 3 N) := by rw [disjoint_left];intro i hi hi';simp at hi;have := (mem_Icc.mp hi').1;omega
  change (∑ r ∈ Icc 1 N, d r) < _
  rw [hsplit,sum_union hdis]
  simp only [sum_insert (by decide : (1:Nat) ∉ ({2}:Finset Nat)),sum_singleton]
  have := h1 1
  have := h1 2
  omega
end Koala6977.Low.Kill
namespace Koala6977.Low.Surface
open Finset MvPolynomial Koala6977.Low.Last
open K1 (I K)
open K1_13_6 (GenericField GeoJets)
open Koala6978.Jet4.Subcase2b Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Descent (Messages6977)
open Koala6978.Jet4.Row4Bank24000 (maxOrder24000)

/-- A common minimum of 535 is incompatible with the 69.77 shifted bank
for any genuine family of noncontinued marked surfaces. -/
theorem min535 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (T : Finset (Ideal GeoJets)) (marks : Ideal GeoJets → Finset K)
    (hgood : ∀ z ∈ T, GoodSurface2b hm z (marks z))
    (hmin : ∀ f : GenJets, f ≠ 0 → (∀ z ∈ T, f ∈ P z) → 535 ≤ linWeight 1 5 9 (shape4 f)) :
    (∑ r ∈ Icc 1 (maxOrder24000-1), Module.finrank GenericField
      (Koala6977.Low.Kill.space T P (fun z hz => prime_of_good (hgood z hz)) r)) <
      697598338040624532 := by
  classical
  have hh z (hz : z ∈ T) : (P z).height ≤ 2 :=
    ((height_comap_genToGeo_eq (hgood z hz).hZ_prime).trans (hgood z hz).hZ_ht).le
  apply Koala6977.Low.Kill.all_orders T P _ hh hmin _ _ (by decide)
  rcases surface_divisibility hm T marks hgood with h | ⟨gen,hgens,hmem,hdiv⟩
  · exact Or.inl h
  · exact Or.inr ⟨_,Finset.prod_ne_zero_iff.mpr (fun q hq => (hgens q hq).1.ne_zero),hmem,hdiv⟩

end Koala6977.Low.Surface
