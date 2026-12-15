import ProximityPrize.SubmissionLower.Band2429_BankRealAxis
import ProximityPrize.SubmissionLower.Mix86Graph

set_option Elab.async false
set_option autoImplicit false

namespace Research6966.Leaf86
open Polynomial Finset Module
open K1_14 (FX Seeds Jet L Shape)
open K1_14_1 (PoleData CRTLift centerEval jetConstant)
open K1_14_3 (SeedField SeedClosure Parent Surface fibreRow ProjectedProduct)
open PadeRank (Plane)
open KoalaRect (rectEvaluated rectComplete area)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false

private abbrev E:=SeedClosure
private abbrev f:=algebraMap SeedField E

/- Rectangular coefficient count on the quotient *before* scalar extension.
   The degree and scalar computations adapt PadeResidualBank and PadeBankRank. -/
private theorem fibre_top {Q:Jet} (qn:Q≠0) : (fibreRow Q).natDegree=Q.natDegree ∧
    (fibreRow Q).leadingCoeff.natDegree=Q.leadingCoeff.natDegree ∧ fibreRow Q≠0 := by
  let l:=K1_14_3.seedGeneric
  have inj:Function.Injective l:=f.injective.comp (IsFractionRing.injective Seeds SeedField)
  have maps:=map_injective l inj
  change (Q.map (mapRingHom l)).natDegree=_ ∧ (Q.map (mapRingHom l)).leadingCoeff.natDegree=_ ∧ _≠0
  rw [natDegree_map_eq_of_injective maps,leadingCoeff_map_of_injective maps]
  change _ ∧ (Q.leadingCoeff.map l).natDegree=_ ∧ Q.map (mapRingHom l)≠0
  rw [natDegree_map_eq_of_injective inj]
  exact ⟨rfl,rfl,(map_ne_zero_iff (mapRingHom (mapRingHom l)) (map_injective _ maps)).mpr qn⟩

private theorem total_scalar (c:E) : Pade.totalJet (jetConstant c)=0 := by
  apply Nat.eq_zero_of_le_zero
  apply (Pade.totalJet_le _ 0).mpr
  intro j i ne
  by_cases hj:j=0
  · subst j
    by_cases hi:i=0
    · omega
    · exact False.elim (ne (by simp [jetConstant,coeff_C,hi]))
  · exact False.elim (ne (by simp [jetConstant,coeff_C,hj]))

private theorem native_degrees {G:Pade.Row SeedField} (gp:G.primitive) (N:PadeNativeQuotient.Native G)
    {Q:Jet} (qn:Q≠0) (t:ℕ) :
    Pade.totalJet (fibreRow (N.poly^t*Q))=t*G.graphDegree+Pade.totalJet (fibreRow Q) ∧
    (N.poly^t*Q).natDegree=t+Q.natDegree := by
  have gpn:=(G.primitive_map f).mpr gp
  have eq:fibreRow (N.poly^t*Q)=(fibreRow N.poly)^t*fibreRow Q := by
    change K1_14_1_4.doubleMap K1_14_3.seedGeneric (N.poly^t*Q)=_
    rw [map_mul,map_pow];rfl
  have nTop:=fibre_top N.primitive.ne_zero
  have qTop:=fibre_top qn
  have td:Pade.totalJet (fibreRow N.poly)=G.graphDegree:=by
    rw [N.eq]
    change Pade.totalJet (jetConstant N.scalar*(G.map f).polynomial)=_
    rw [Pade.totalJet_mul (show (jetConstant N.scalar:Plane E)≠0 from C_ne_zero.mpr (C_ne_zero.mpr N.nonzero)) ((G.map f).polynomial_ne gpn),
      total_scalar,zero_add,(G.map f).total_polynomial gpn,Pade.Row.degree_map]
  have powd (k:ℕ):Pade.totalJet ((fibreRow N.poly)^k)=k*G.graphDegree := by
    induction k with
    | zero=>simp [Pade.totalJet,Pade.jetVars]
    | succ k ih=>rw [pow_succ,Pade.totalJet_mul (pow_ne_zero _ nTop.2.2) nTop.2.2,ih,td,Nat.succ_mul]
  have slope:N.poly.natDegree=1 := by
    rw [←nTop.1,N.eq]
    change (jetConstant N.scalar*(G.map f).polynomial).natDegree=1
    rw [natDegree_mul (show (jetConstant N.scalar:Plane E)≠0 from C_ne_zero.mpr (C_ne_zero.mpr N.nonzero))
      ((G.map f).polynomial_ne gpn),(G.map f).slope_degree gpn];simp [jetConstant]
  rw [eq,Pade.totalJet_mul (pow_ne_zero _ nTop.2.2) qTop.2.2,powd,
    natDegree_mul (pow_ne_zero _ N.primitive.ne_zero) qn,natDegree_pow,slope,mul_one]
  exact ⟨rfl,rfl⟩

open PadeBankRank (fibre slots slot_count seed_in_slots)
private def seed : Seeds →ₐ[FX] E :=
  IsScalarTower.toAlgHom FX Seeds E

private theorem seed_eq : seed.toRingHom=K1_14_3.seedGeneric := by
  apply RingHom.ext
  exact IsScalarTower.algebraMap_apply Seeds SeedField E

private theorem fibre_inj : Function.Injective fibre :=
  map_injective _ (map_injective _ ((algebraMap SeedField E).injective.comp
    (IsFractionRing.injective Seeds SeedField)))

def genericSpan (V : Submodule FX Jet) : Submodule E (Plane E) :=
  Submodule.span E (fibre '' (V : Set Jet))

theorem dimension (V:Submodule FX Jet) (U:Fin 2→ℕ)
    (bounds:∀Q∈V,Q≠0→∀i,PadeNativeQuotient.axis Q i≤U i)
    (finiteSpan:FiniteDimensional E (genericSpan V)) :
    finrank FX V ≤ finrank E (genericSpan V) * KoalaRect.area U := by
  classical
  let H:=genericSpan V
  haveI : FiniteDimensional E H := finiteSpan
  by_cases finite:FiniteDimensional FX ↥V
  · let f:↥V→ₗ[FX]H := (fibre.comp V.subtype).codRestrict (H.restrictScalars FX)
      (fun x=>Submodule.subset_span ⟨x.val,x.property,rfl⟩)
    let L:Plane E →ₗ[E] (ℕ×ℕ→E) := LinearMap.pi (fun t=>
      (Polynomial.lcoeff E t.2).comp ((Polynomial.lcoeff E[X] t.1).restrictScalars E))
    have inject:Function.Injective L := by
      intro x y eq
      ext j i
      exact congrFun eq (j,i)
    apply le_trans (BoundaryRank.slots_times_rank (slots U) _ H V rfl (L.comp H.subtype) f
      (inject.comp Subtype.val_injective) (fun _ _ eq=>Subtype.ext (fibre_inj (congrArg Subtype.val eq))) ?_)
    · exact Nat.mul_le_mul_left _ (slot_count U)
    · intro x t
      change ((fibreRow x.val).coeff t.1).coeff t.2 ∈ slots U
      simp only [fibreRow,coeff_map,coe_mapRingHom]
      rw [←seed_eq]
      apply seed_in_slots
      intro i
      by_cases zero:x.val=0
      · simp [zero]
      exact (PadeNativeQuotient.axis_le x.val i (U i)).mp (bounds _ x.property zero i) t.1 t.2
  · rw [show finrank FX V=0 from Module.finrank_of_not_finite finite]
    exact Nat.zero_le _

theorem quotientBox (V:Submodule FX Jet) {G:Pade.Row SeedField} (gp:G.primitive)
    (N:PadeNativeQuotient.Native G) (t b j:ℕ)
    (product:∀ Q∈V,fibreRow (N.poly^t*Q) ∈ PadeRank.box E b j) :
    genericSpan V ≤ PadeRank.box E (b-t*G.graphDegree) (j-t) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨Q,hq,rfl⟩
  by_cases nz:Q=0
  · rw [nz,map_zero]; exact Submodule.zero_mem _
  have full:=mul_ne_zero (pow_ne_zero t N.primitive.ne_zero) nz
  have p := (PadeRank.mem_box (fibre_top full).2.2).mp (product Q hq)
  have d := native_degrees gp N nz t
  rw [d.1,(fibre_top full).1,d.2] at p
  apply (PadeRank.mem_box (fibre_top nz).2.2).mpr
  rw [(fibre_top nz).1]
  omega

theorem stripOff {G:Pade.Row SeedField} (N:PadeNativeQuotient.Native G)
    (t k:ℕ) (Q:Jet) (y v:E) (miss:(G.map f).a.eval y*v≠(G.map f).b.eval y)
    (whole:fibreRow (N.poly^t*Q)∈(TerminalProjection.fibrePoint y v)^k) :
    fibreRow Q∈(TerminalProjection.fibrePoint y v)^k := by
  have mapped:fibreRow (N.poly^t*Q)=(jetConstant N.scalar)^t*((G.map f).polynomial^t*fibreRow Q) := by
    change K1_14_1_4.doubleMap K1_14_3.seedGeneric (N.poly^t*Q)=_
    rw [map_mul,map_pow]
    change (fibreRow N.poly)^t*fibreRow Q=_
    rw [N.eq,mul_pow,mul_assoc]
  rw [mapped] at whole
  have unit:IsUnit (jetConstant N.scalar:SeedClosure[X][X]) := isUnit_C.mpr (isUnit_C.mpr N.nonzero.isUnit)
  have bare:(G.map f).polynomial^t*fibreRow Q∈(TerminalProjection.fibrePoint y v)^k := by
    obtain ⟨w,ew⟩:=unit.pow t
    rw [←ew] at whole
    have m:=((TerminalProjection.fibrePoint y v)^k).mul_mem_left (↑w⁻¹) whole
    simpa only [←mul_assoc,Units.inv_mul,one_mul] using m
  clear whole mapped
  induction t with
  | zero=>simpa using bare
  | succ t ih=>
    rw [pow_succ' (G.map f).polynomial t,mul_assoc] at bare
    exact ih (PadeJetOrder.strip_off (G.map f).a (G.map f).b _ y v k miss bare)

theorem span_order (V:Submodule FX Jet) (S:Finset E) (v:E→E) (k:ℕ)
    (bound:∀ Q∈V,Q≠0→∀ y∈S,fibreRow Q∈(TerminalProjection.fibrePoint y (v y))^k) :
    ∀Q∈genericSpan V,∀ y∈S,Q∈(TerminalProjection.fibrePoint y (v y))^k := by
  intro Q mem y hy
  let I:Ideal (Plane E):=(TerminalProjection.fibrePoint y (v y))^k
  apply (show genericSpan V ≤ I.restrictScalars E from ?_) mem
  apply Submodule.span_le.mpr
  rintro _ ⟨P,hP,rfl⟩
  by_cases hn:P=0
  · rw [hn,map_zero];exact Submodule.zero_mem _
  exact bound _ hP hn y hy

end
end Research6966.Leaf86
