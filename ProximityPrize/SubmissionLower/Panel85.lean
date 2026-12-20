import ProximityPrize.SubmissionLower.PanelFees85
set_option autoImplicit false
set_option maxHeartbeats 2500000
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

namespace Retained
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable {D:Retained hm} {J:Columns} {W H:GenJets} {n:ℕ} {a:ℕ → GenJets}

open Solve12.Packs

theorem panel85 (D:Retained hm) {J:Columns} (src:D.Source85 J)
    {p d cap:ℕ} {B:Shape} {W H:GenJets} {n:ℕ} {a:ℕ → GenJets}
    (hfee:∀ u v, Fees85 u v → dot v (clip B) < 1920*u*d*(cap+1))
    (gap:p=13920 ∨ (p=32160 ∧ 32160*B.j ≤ 13920*B.b))
    (hbank:InBox B bank) (hn:W≠0) (hbox:InBox (shape4 W) B) (ho:OnAll D.data d W)
    (sp:Proof05.SplitAt 350 W H n a)
    (small:∀ i ∈ range n,1920*mass D.data D.T (a i) ≤ smallCost p common85 (shape4 (a i))) :
    D.paid.card ≤ cap:=by
  obtain ⟨u,v,fee,big⟩:=available85 src hn (Proof05.box_trans hbox hbank) sp
  have sm (i:ℕ) (hi:i ∈ range n):
      1920*u*mass D.data D.data.T (a i) ≤ smallCost p v (shape4 (a i)):=by
    obtain ⟨_,hb,hj⟩:=shares85 fee
    rw [mul_comm 1920 u,mul_assoc]
    refine (Nat.mul_le_mul_left u (small i hi)).trans ?_
    unfold smallCost
    rw [mul_add,←mul_assoc,←mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hb) (Nat.mul_le_mul_right _ hj)
  have pay:d*D.paid.card ≤ mass D.data D.T W:=by
    rw [D.paid_card,mul_sum]
    exact sum_le_sum fun P hP =>Nat.mul_le_mul_right _ (D.data.order P hP d _ hn (ho P hP))
  have nz:H*(∏ i ∈ range n, a i)≠0:=sp.eq ▸ hn
  have hz:=mul_ne_zero_iff.mp nz
  have bound:1920*u*d*D.paid.card ≤ dot v (clip B):=by
    rw [mul_assoc (1920*u) d]
    refine (Nat.mul_le_mul_left _ pay).trans ?_
    change 1920*u*mass D.data D.data.T W ≤ _
    rw [sp.eq,mass_mul D.data D.additive hz.1 hz.2,
      mass_prod D.data D.additive _ _ hz.2,mul_add,mul_sum]
    exact (Nat.add_le_add big (sum_le_sum sm)).trans (bill85 sp hn hbox gap v)
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (bound.trans_lt (hfee u v fee)))

theorem full_fee85 (u:ℕ) (v:Shape) (fees:Fees85 u v):
    dot v (clip bank) < 1920*u*456*(256600000000000000+1):=by
  rcases fees with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
end Retained
end
end Koala6979.Proof07

