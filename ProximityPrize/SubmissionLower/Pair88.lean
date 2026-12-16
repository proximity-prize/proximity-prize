import ProximityPrize.SubmissionLower.Spend88
import ProximityPrize.SubmissionLower.Hard88
import ProximityPrize.SubmissionLower.Joint88

/-! If two large irreducibles are simultaneously obstructed, divide the
layers by the two forced powers. Each interval certificate need only use
one nominal shape, since the excess b,j admits a monomial correction. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
namespace Koala6979.Proof07
noncomputable section
open Finset
open K1 (K)
open K1_13 (Shape InBox Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2b (GenJets)
open Koala6978.Jet4.Subcase2bCore
open Part41
open Part19 (Messages6979)
open scoped Classical BigOperators
local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

open Pass86
namespace Retained
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable {D:Retained hm} {J:Columns} {W H:GenJets} {n:ℕ} {a:ℕ → GenJets}

open Part41.Slices88
open Solve12 (Budget88 rent88)

def PickB (m a b:ℕ):ℕ:=if a=edge89 m then edgeB89 m else m-5*b-(b-a+1)/2
def PickT (a b:ℕ):ℕ:=if a=b then a/3 else (a+2)/3

instance (m a b c d:ℕ):Decidable (FitsJ88 m a b c d):=by unfold FitsJ88;infer_instance


structure SecondInfo where
  idx:ℕ
  k:ℕ
  s:ℕ
  z:ℕ
  last:ℕ

/-- A compact encoding of the second factor tests. Each row says how
far the next interval extends, which of at most eight local charts it
uses, and the layer, step, and number of chords in its rank bound.
Unconsumed digits have no mathematical role. Every consumed row is
tested, including coverage and the last unbounded interval. -/
def entry93 (d:ℕ):SecondInfo :=⟨d%8,347+(d/8)%81,1+(d/648)%129,(d/83592)%113,d/9445896⟩

def pairCheck88 (u stop v:ℕ) (x:Shape) (hi:ℕ) (get:ℕ→Tag) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | n+1,a,Q =>
    let e:=entry93 (Q%370000000)
    let top:=a+e.last
    let b:=PickB (norm89 u) a top
    let t:=PickT a top
    decide (FitsJ88 (norm89 u) a top b t) &&
    testCurve 430 3 (cost88 (stop+1) v (get e.idx).root x.b x.j x.t hi b a 0 t) e.k e.s e.z &&
    (if a=edge89 (norm89 u) then true else pairCheck88 u stop v x hi get n (top+1) (Q/370000000))

variable {cap u v stop:ℕ} {f:GenJets} {x y:Shape}

theorem Pressure.layerWide (P:D.Pressure J cap):
    Losses (ranks D.data J) 765:=
  losses_of_prime_cases D.data P.src.down P.src.box D.height P.src.cases (by decide)

theorem Pressure.others (P:D.Pressure J cap) (bad:¬D.paid.card≤cap)
    (hf:Irreducible f) (hp:(shape4 f).b<K1.p)
    (common:∀ W∈layer D.data J (stop+1),f∣W)
    (hx:InBox x (shape4 f)) (hy:InBox (shape4 f) y) (hj:x.j=(shape4 f).j)
    {get:ℕ→Tag} {n Q:ℕ}
    (used:∀ i, Chart85 D.data (get i).root → D.paid.card≤cap)
    (good:pairCheck88 u stop v x y.t get n 0 Q=true):
    D.Others88 J u v f:=by
  intro g hg gp gw hne
  by_contra! comm
  suffices choice:∀ a Q, a≤(shape4 g).j → pairCheck88 u stop v x y.t get n a Q=true → False from
    choice 0 Q (Nat.zero_le _) good
  clear good Q
  induction n with
  | zero => simp [pairCheck88]
  | succ n ih =>
    intro i Q hi h
    rw [pairCheck88] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨plan,test⟩,later⟩:=h
    by_cases hz:i=edge89 (norm89 u) ∨ (shape4 g).j ≤ i +(entry93 (Q%370000000)).last
    · have range:=index_range g
      have trim:=trim_range88 (of_decide_eq_true plan) hi hz gw range.1 range.2
      have chart:=chartByNorm88 D.data P.src.down P.src.box P.src.count D.height P.layerWide
        P.src.supply hf hp common hg gp comm hne hx.1 hj hx.2.2 hy.2.2 trim test
      exact bad (used _ chart)
    rw [ite_eq_right (fun e=>hz (Or.inl e))] at later
    exact ih _ _ (by omega) later

/-- Reuse an already-proved escape bound for the other factors to
advance the bound. The first step also accepts the basic affine tariff. -/
abbrev Note93:=Tag × ℕ
structure Phase93 where
  dest:ℕ
  width:ℕ
  depth:ℕ
  first:Note93
  rest:List Note93
  rows:ℕ
  data:ℕ

def choose93 (c:Note93) : List Note93 → ℕ → Note93
  | [],_ => c
  | _::_,0 => c
  | a::r,n+1 => choose93 a r n

def rates93 (u stop v:ℕ) (x y:Shape) (w d:ℕ) (N:Note93):Bool:=
  if N.2=0 then spend u stop N.1 0 ⟨0,0,0⟩ ⟨0,0,0⟩ else
  let a:=N.2-1
  let b:=a/4194304
  testPrice88 430 3 u v stop N.1 x y false w d (370+a%64) (a/64%256) (a/16384%256) &&
  testPrice88 413 14 u v stop N.1 x y false w d (370+b%64) (b/64%256) (b/16384%256)

def Phase93.get (p:Phase93) (i:ℕ):Tag:=(choose93 p.first p.rest i).1

def phases93 (u stop target:ℕ) (x y:Shape) : ℕ → List Phase93 → Bool
  | v,[] => decide (target=v)
  | v,p::ps =>
    (p.first::p.rest).all (rates93 u stop v x y p.width p.depth) &&
    pairCheck88 u stop p.dest x y.t p.get p.rows 0 p.data &&
    phases93 u stop target x y p.dest ps

theorem choose_ok93 (h:Note93→Bool) (c:Note93) (r:List Note93) (i:ℕ)
    (ok:(c::r).all h=true):h (choose93 c r i)=true:=by
  induction r generalizing c i with
  | nil => simpa [choose93] using ok
  | cons a r ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases i with
    | zero => exact ok.1
    | succ i => exact ih a i ok.2

theorem Pressure.relay (P:D.Pressure J cap) (bad:¬D.paid.card≤cap)
    (all:D.AllOpen88 J u) (hf:Irreducible f) (hp:(shape4 f).b<K1.p)
    (hw:norm89 u≤weight f)
    (common:∀ W∈layer D.data J (stop+1),f∣W)
    (hx:InBox x (shape4 f)) (hy:InBox (shape4 f) y) (hj:x.j=(shape4 f).j)
    {ps:List Phase93} (good:phases93 u stop v x y u ps=true):
    D.Others88 J u v f:=by
  have seed:D.Others88 J u u f:=fun g hg gp gw _=>all.1 g hg gp gw
  suffices step:∀ a,D.Others88 J u a f → phases93 u stop v x y a ps=true → D.Others88 J u v f from
    step u seed good
  clear good seed
  induction ps with
  | nil =>
    intro a early go
    rw [phases93] at go
    rwa [of_decide_eq_true go]
  | cons p ps ih =>
    intro a early go
    rw [phases93] at go
    simp only [Bool.and_eq_true] at go
    obtain ⟨⟨fees,tests⟩,done⟩:=go
    refine ih p.dest (P.others bad hf hp common hx hy hj ?_ tests) done
    intro i chart
    have pay:=choose_ok93 _ p.first p.rest i fees
    rw [rates93] at pay
    split at pay
    · exact P.success all chart pay
    simp only [Bool.and_eq_true] at pay
    exact P.rejected all early chart hf hp hw hx hy hj (mix:=false)
      (by intro h;cases h) common pay.1 pay.2
end Retained
end
end Koala6979.Proof07
