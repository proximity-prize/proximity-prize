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

structure Second where
  last:ℕ
  tag:Tag
  k:ℕ
  s:ℕ
  z:ℕ

def PickB (m a b:ℕ):ℕ:=if a=edge89 m then edgeB89 m else m-5*b-(b-a+1)/2
def PickT (a b:ℕ):ℕ:=if a=b then a/3 else (a+2)/3

instance (m a b c d:ℕ):Decidable (FitsJ88 m a b c d):=by unfold FitsJ88;infer_instance

def pairCheck88 (u stop v:ℕ) (x:Shape) (hi:ℕ) : ℕ → List Second → Bool
  | _,[] => false
  | a,Q::qs =>
    let b:=PickB (norm89 u) a Q.last
    let t:=PickT a Q.last
    decide (FitsJ88 (norm89 u) a Q.last b t) &&
    spend u stop Q.tag 0 ⟨0,0,0⟩ ⟨0,0,0⟩ &&
    testCurve 435 3 (cost88 (stop+1) v Q.tag.root x.b x.j x.t hi b a 0 t) Q.k Q.s Q.z &&
    (if a=edge89 (norm89 u) then true else pairCheck88 u stop v x hi (Q.last+1) qs)

variable {cap u v stop:ℕ} {f:GenJets} {x y:Shape}

theorem Pressure.layerWide (P:D.Pressure J cap):
    Losses (ranks D.data J) 765:=
  losses_of_prime_cases D.data P.src.down P.src.box D.height P.src.cases (by decide)

theorem Pressure.others (P:D.Pressure J cap) (bad:¬D.paid.card≤cap)
    (all:D.AllOpen88 J u) (hf:Irreducible f) (hp:(shape4 f).b<K1.p)
    (common:∀ W∈layer D.data J (stop+1),f∣W)
    (hx:InBox x (shape4 f)) (hy:InBox (shape4 f) y) (hj:x.j=(shape4 f).j)
    {qs:List Second} (good:pairCheck88 u stop v x y.t 0 qs=true):
    D.Others88 J u v f:=by
  intro g hg gp gw hne
  by_contra! comm
  suffices choice:∀ a, a≤(shape4 g).j → pairCheck88 u stop v x y.t a qs=true → False from
    choice 0 (Nat.zero_le _) good
  clear good
  induction qs with
  | nil => simp [pairCheck88]
  | cons Q qs ih =>
    intro i hi h
    rw [pairCheck88] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨plan,fee⟩,test⟩,later⟩:=h
    by_cases hz:i=edge89 (norm89 u) ∨ (shape4 g).j≤Q.last
    · have range:=index_range g
      have trim:=trim_range88 (of_decide_eq_true plan) hi hz gw range.1 range.2
      have chart:=chartByNorm88 D.data P.src.down P.src.box P.src.count D.height P.layerWide
        P.src.supply hf hp common hg gp comm hne hx.1 hj hx.2.2 hy.2.2 trim test
      exact bad (P.success all chart fee)
    rw [ite_eq_right (fun e=>hz (Or.inl e))] at later
    exact ih _ (by omega) later


end Retained
end
end Koala6979.Proof07

