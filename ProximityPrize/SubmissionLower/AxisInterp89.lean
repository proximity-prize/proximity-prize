import ProximityPrize.SubmissionLower.AxisFits89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

variable {d D W t:ℕ}

abbrev inputs (t W d D:ℕ) :=
  (↥(cube (t+1) (t+1) (d+1))) × (↥(cube (t+1) (t+1) (d+1))) ×
  (↥(cube (t+1) (t+1) (W+d-D+1)))
abbrev outputs (t W d:ℕ) := cube (t+W+1) (t+W+1) (W+d+1)

local instance cube_group (a b c:ℕ) : AddCommGroup ↥(cube a b c) :=
  Submodule.addCommGroup (R:=FX) (M:=Equation) (cube a b c)

theorem wins (broad:D≤W) (ptr:D≤2*d+1) :
    ∃ t:ℕ,finrank FX (outputs t W d)<finrank FX (inputs t W d D) := by
  let t:=(W*W+2*W)*(W+d+1)
  refine ⟨t,?_⟩
  unfold inputs outputs
  rw [Module.finrank_prod,Module.finrank_prod,cube_dim,cube_dim,cube_dim]
  have pay:t+1>(W*W+2*W)*(W+d+1):=by simp [t]
  have row:(t+1)*(t+1)*(W+d+2) ≤ (t+1)*(t+1)*(d+1)+
      ((t+1)*(t+1)*(d+1)+(t+1)*(t+1)*(W+d-D+1)):=by
    simp only [←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  apply lt_of_lt_of_le _ row
  have large:(W*W+2*W)*(W+d+1)*(t+1)<(t+1)*(t+1):=
    Nat.mul_lt_mul_of_pos_right pay (by omega)
  have ex:0≤t*W*W*(W+d+1):=Nat.zero_le _
  nlinarith only [large,ex]

def relation (R S H:Equation) (t W d D:ℕ) : inputs t W d D →ₗ[FX] Equation where
  toFun p:= p.1.val * R - p.2.1.val * S - p.2.2.val * H
  map_add' p q:=by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add];ring
  map_smul' c p:=by
    simp only [Prod.smul_fst,Prod.smul_snd,SetLike.val_smul,RingHom.id_apply,
      smul_mul_assoc,smul_sub]

theorem relation_bound {R S:Equation}
    (broad:D≤W) (r:Fits R W W W) (s:Fits S W W W) (h:Fits H W W D)
    (p:inputs t W d D) : relation R S H t W d D p ∈ outputs t W d := by
  change p.1.val*R - p.2.1.val*S - p.2.2.val*H ∈ outputs t W d
  refine Submodule.sub_mem (R:=FX) (M:=Equation) (outputs t W d) ?_ ?_
  · refine Submodule.sub_mem (R:=FX) (M:=Equation) (outputs t W d) ?_ ?_
    · exact mem_cube.mpr (((mem_cube.mp p.1.property).mul r).mono le_rfl le_rfl (by omega))
    · exact mem_cube.mpr (((mem_cube.mp p.2.1.property).mul s).mono le_rfl le_rfl (by omega))
  · exact mem_cube.mpr (((mem_cube.mp p.2.2.property).mul h).mono le_rfl le_rfl (by omega))

theorem null_pair {R S:Equation} (hn:H≠0)
    (broad:D≤W) (ptr:D≤2*d+1)
    (r:Fits R W W W) (s:Fits S W W W) (h:Fits H W W D) :
    ∃ A B:Equation,axisDegree A 1 ≤ d ∧ axisDegree B 1 ≤ d ∧
      H∣(A*R-B*S) ∧ (A≠0 ∨ B≠0) := by
  obtain ⟨t,rich⟩:=wins broad ptr
  let f:inputs t W d D →ₗ[FX] outputs t W d :=
    (relation R S H t W d D).codRestrict _ (relation_bound broad r s h)
  have no:¬Function.Injective f:=fun inj=>rich.not_ge (LinearMap.finrank_le_finrank_of_injective inj)
  unfold Function.Injective at no
  push Not at no
  obtain ⟨u,v,same,notSame⟩:=no
  let p:=u-v
  have pn:p≠0:=sub_ne_zero.mpr notSame
  have zer:f p=0:=by unfold p;rw [map_sub,same,sub_self]
  have eq:=congrArg (fun q:outputs t W d=>q.val) zer
  change p.1.val*R - p.2.1.val*S - p.2.2.val*H=0 at eq
  have same:=sub_eq_zero.mp eq
  rw [mul_comm _ H] at same
  refine ⟨p.1.val,p.2.1.val,(mem_cube.mp p.1.property).snd,
    (mem_cube.mp p.2.1.property).snd,⟨_,same⟩,?_⟩
  by_contra! both
  rw [both.1,both.2,zero_mul,zero_mul,sub_zero (0:Equation)] at same
  have rem: p.2.2.val=0:=(mul_eq_zero.mp same.symm).resolve_left hn
  exact pn (Prod.ext (Subtype.ext both.1) (Prod.ext (Subtype.ext both.2) (Subtype.ext rem)))

end Research6966.AxisWitness89
end

