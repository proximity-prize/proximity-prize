import ProximityPrize.SubmissionLower.Vary7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open Finset
open Koala7000.TriNodeRank (triLayerIndex triLayerRank triLayerCount triCount triDegreeSum triIndexSum triRank)
open K1 (I)
open scoped BigOperators


def wFast (x : Box) (k W : ℤ) : ℤ :=
  area x * (W * rFast x.d x.r - k * dFast x.d x.r + iFast x.d x.r)
def pFast (x : Box) (g : ℤ) : ℤ := g * rFast x.d x.r - dFast x.d x.r
def gFast (x y : Box) (s c g : ℕ) (h l : ℤ) : ℤ :=
  let z := y-x
  let W := plain s c l
  wFast y (131071-h) W - wFast z (131071-h) (W-l+2*h) -
    h*(edge y*pFast y g-edge z*pFast z ((g : ℤ)-dep x))

def oFast (x : Box) (n : ℕ) : ℤ := (area x : ℤ) * rank2 n x.d x.r
def tFastO (x y : Box) (s c i : ℕ) : ℤ :=
  oFast y (s-c*i) - oFast (y-x) (s-(c+1)*i)

lemma gFast_eq (x y : Box) (s c g : ℕ) (hy : y.r ≤ y.d) (hz : (y-x).r ≤ (y-x).d) :
    gFast x y s c g = gain x y s c g := by
  obtain ⟨a,b,d⟩ := stats_exact y.d y.r hy
  obtain ⟨a',b',d'⟩ := stats_exact (y-x).d (y-x).r hz
  funext h l
  simp only [gFast,gain,wFast,pFast,mass,per,R,Dsum,Jsum,a,b,d,a',b',d']

lemma tFastO_eq (x y : Box) (s c : ℕ) (hy : y.r ≤ y.d) (hz : (y-x).r ≤ (y-x).d) :
    tFastO x y s c = taxO x y s c := by
  funext i
  simp only [tFastO,taxO,ov,oFast,rank2_eq _ _ _ hy,rank2_eq _ _ _ hz]

def through (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => f (n+1) && through f n

lemma through_ok {f : ℕ → Bool} {n : ℕ} (h : through f n = true) :
    ∀ i ≤ n, f i = true := by
  induction n with
  | zero => intro i hi;rw [Nat.eq_zero_of_le_zero hi];exact h
  | succ n ih =>
    rw [through,Bool.and_eq_true] at h
    intro i hi
    by_cases he : i = n+1
    · exact he.symm ▸ h.1
    exact ih h.2 i (by omega)

def Band.heightFloor (B : Band) : ℕ :=
  if B.d = 3 ∧ B.r = 1 ∧ B.hi < 381932 then 3760 else 3738

def test4 (k : ℕ) (f g : ℤ → ℤ → ℤ) (l u : ℕ) : Bool :=
  decide (g k l < f k l ∧ g k u < f k u ∧
    g 4657 l < f 4657 l ∧ g 4657 u < f 4657 u)

lemma test4_ok {k : ℕ} {f g : ℤ → ℤ → ℤ} {l u : ℕ} (hf : Separated f) (hg : Separated g)
    (hc : test4 k f g l u = true)
    {h x : ℕ} (hh : k ≤ h) (hh' : h ≤ 4657) (hl : l ≤ x) (hl' : x ≤ u) :
    g h x < f h x := by
  simp only [test4,decide_eq_true_eq] at hc
  exact hf.above hg (a := k) (b := 4657) (c := l) (d := u)
    (by omega) (by omega) (by omega) (by omega) hc

def normalTest (w : SupportLine) (t : ℕ → ℤ) (i : ℕ) : Bool :=
  let z := t i
  decide (z ≤ w.m ∧ z ≤ w.q + w.p*i)

def specialTest (w : SupportLine) (t : ℕ → ℤ) (i : ℕ) : Bool :=
  let z := t i
  decide (z ≤ w.m ∧ (i < 3 → z ≤ w.m-w.p) ∧ (i < 2 → z ≤ w.m-2*w.q) ∧ (i = 2 → z ≤ w.m-w.q))

def testPrice (B : Band) (a b : ℕ) (w : SupportLine) : Bool :=
  let x := B.atBox a b
  let t := tFastO x B.y B.s B.c
  let f := gFast x B.y B.s B.c B.g
  if B.bonus then
    decide (B.d ≤ 4 ∧ B.r = 1 ∧ 0 ≤ w.p ∧ 0 ≤ w.q) &&
    through (specialTest w t) (B.d+B.r) &&
    (decide (B.hi + 2*4657 + 1 < 393213) || test4 B.heightFloor f (richCost w) B.lo B.hi) &&
    test4 B.heightFloor f (fun _ => poorCost w) B.lo B.hi
  else
    decide (0 ≤ w.p ∧ w.q ≤ w.m) &&
    through (normalTest w t) (B.d+B.r) &&
    test4 B.heightFloor f (fun _ => plainCost w) B.lo B.hi

lemma testPrice_ok {B : Band} {h l a b : ℕ} {v : I → ℕ} {w : SupportLine}
    (hy : B.y.r ≤ B.y.d) (hz : B.y.r-B.r ≤ B.y.d-B.d)
    (hc : testPrice B a b w = true) (hl : B.lo ≤ l) (hl' : l ≤ B.hi)
    {a' b' : ℕ} (hv : CaseData (B.atBox a' b') h l v) :
    Profits B h l v a b := by
  let x := B.atBox a b
  have hzz : (B.y-x).r ≤ (B.y-x).d := hz
  simp only [testPrice,gFast_eq (B.atBox a b) _ _ _ _ hy hzz,tFastO_eq (B.atBox a b) _ _ _ hy hzz] at hc
  have hcap : ∀ j, v j ≤ B.d+B.r := hv.cap
  have hfloor : B.heightFloor ≤ h := by
    unfold Band.heightFloor
    split
    · next hh => exact hv.shortHeight hh.1 hh.2.1 (lt_of_le_of_lt hl' hh.2.2)
    · exact hv.hmin
  have hf := gain_sep x B.y B.s B.c B.g
  split at hc
  · simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hd,hr,hp,hq⟩,ht⟩,he⟩,he'⟩ := hc
    have h : ∀ j, RichCap w (taxO x B.y B.s B.c) (v j) :=
      fun j => by
        have hu := through_ok ht _ (hcap j)
        simp only [specialTest,normalTest,decide_eq_true_eq] at hu
        exact hu
    rcases hv.bonus hd hr with high|low
    · rcases he with hno|he
      · obtain ⟨_, _, hsum⟩ := high
        have hhi := hv.hmax
        omega
      · exact lt_of_le_of_lt (rich_upper hp h high)
          (test4_ok hf (high_sep w) he hfloor hv.hmax hl hl')
    · exact lt_of_le_of_lt (poor_upper hq h low)
        (test4_ok hf (low_sep w) he' hfloor hv.hmax hl hl')
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hp,hq⟩,ht⟩,he⟩ := hc
    have h : ∀ j, FlatCap w (taxO x B.y B.s B.c) (v j) :=
      fun j => by
        have hu := through_ok ht _ (hcap j)
        simp only [specialTest,normalTest,decide_eq_true_eq] at hu
        exact hu
    exact lt_of_le_of_lt (plain_upper hp hq h hv.paid)
      (test4_ok hf (normal_sep w) he hfloor hv.hmax hl hl')


end
end Koala7034
