import ProximityPrize.SubmissionBinaryLower.FourthNatSelect48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open Family47.LinearJet.Pencil.Reduced.Equiv
def sites (g:Model u₀ u₁ q) (t:K[X]) :=
  Finset.univ.filter fun i:I=> g.k i=1 ∧ t.eval (BinaryIRSProfile.domain i)=0

theorem at_sites {z:K} (d:NativeAt g z (P z) (Az z)) {t:K[X]} (c:Charges d.D t)
    (i:I) (hi:i∈sites g t) (T:Finset K) (sz:6≤ T.card) :
    i∈Az z ∧ X-C (BinaryIRSProfile.domain i) ∣ d.D.gj 0 := by
  obtain ⟨_,hk,ti⟩:=Finset.mem_filter.mp hi
  refine ⟨joint_force47 d i hk ti ((pow_dvd_pow t (show 2≤4 by decide)).trans c.a)
    c.b ((dvd_pow_self _ (by decide:3≠0)).trans c.m2) c.m1 T sz,?_⟩
  have hit:=Fibre47.receiver d.D i (by rw [d.orders,hk])
  have e:(liftH d.D (C (d.D.y i)) 1).eval (BinaryIRSProfile.domain i)=0:=by
    rw [hOne,Fibre47.evalbi,eval_C];exact hit.2
  have tdiv : X-C (BinaryIRSProfile.domain i)∣t:=dvd_iff_isRoot.mpr ti
  have h:=tdiv.trans ((dvd_pow_self _ (by decide:2≠0)).trans (c.germ (C (d.D.y i))))
  rw [hOne] at e
  exact (dvd_sub_right (dvd_iff_isRoot.mpr e)).mp h

theorem et {t A:K[X]} {z:K} (d:NativeAt g z (P z) (Az z)) (c:Charges d.D t)
    (ga:GCD t (d.D.gj 0) A) (am:A.Monic) (T:Finset K) (sz:6≤ T.card) :
    ∃R:K[X],A=R*loc (sites g t) ∧ R.Monic ∧ IsCoprime R (loc (sites g t)) := by
  let E:=loc (sites g t)
  have em:E.Monic:=monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _
  have ea:E∣A:=by
    rw [←pow_one E]
    apply loc_dvd_pow
    intro i hi
    rw [pow_one]
    exact ga.2.2 _ (dvd_iff_isRoot.mpr (Finset.mem_filter.mp hi).2.2) (at_sites d c i hi T sz).2
  obtain ⟨R,hr⟩:=ea
  have eq:A=R*E:=hr.trans (mul_comm _ _)
  have rm:R.Monic:=by
    have e:=(show leadingCoeff A=1 from am)
    rw [eq,leadingCoeff_mul,em.leadingCoeff,mul_one] at e
    exact e
  refine ⟨R,eq,rm,(zcop R E).mpr ?_⟩
  intro x
  by_contra! h
  have ax:zmap x A=0:=by rw [eq,map_mul,h.1,zero_mul]
  have nz:=c.simple x (van_dvd ax ga.1) (van_dvd ax ga.2.1)
  obtain ⟨L,hl⟩:=ga.2.1
  apply nz
  rw [hl,derivative_mul,map_add,map_mul,map_mul,ax,zero_mul,add_zero,eq,derivative_mul,
    map_add,map_mul,map_mul,h.1,h.2,zero_mul,mul_zero,zero_add,zero_mul]

theorem free_sites {z:K} (d:NativeAt g z (P z) (Az z)) {t:K[X]} (c:Charges d.D t)
    (i:I) (hk:g.k i≠0) (hi:i∉sites g t) (T:Finset K) (sz:6≤ T.card) :
    IsCoprime (X-C (BinaryIRSProfile.domain i)) t := by
  apply (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  rw [dvd_iff_isRoot]
  intro hx
  have hi1:g.k i≠1:= fun e=>hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,hx⟩)
  exact Fibre47.thole d.D i (by rw [d.orders];omega) _ c.m1 c.m2 c.a c.b
    (Fibre47.witness d i T sz) hx

end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
