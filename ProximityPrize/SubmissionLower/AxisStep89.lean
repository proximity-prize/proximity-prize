import ProximityPrize.SubmissionLower.AxisSmall89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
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

variable {G:Pade.Row SeedField} {b x d e k t:ℕ}
structure Shelf (q:Surface) (V:Submodule FX Jet) (b x d k t:ℕ):Prop where
  shape : ∀ P∈V,Rows P b (900-t) x (90000-d*t)
  ord : ∀ P∈V, OrderAt q P (k-t)
  capped : ∀ P∈V,P≠0→d*t≤90000

theorem shrink (N:Native G) (gp:G.primitive) (dd:axis N.poly 1=d)
    {V:Submodule FX Jet} (h:Shelf q V b x d k t)
    (Q:Jet) (eq:(N.poly*Q)∈V) (nz:Q≠0) :
    d*(t+1)≤90000 ∧ Rows Q b (900-(t+1)) x (90000-d*(t+1)) ∧ OrderAt q Q (k-(t+1)) := by
  have cap:=h.capped _ eq (mul_ne_zero N.primitive.ne_zero nz)
  have heq : N.poly*Q=N.poly^1*Q:=by rw [pow_one]
  have z:=reduced N gp 1 (h.shape _ eq) heq nz
  have order:=N.remaining_order gp 1 _ heq (h.ord _ eq)
  simp only [one_mul,dd] at z
  rw [Nat.mul_succ]
  refine ⟨by omega,z.2.2.2.mono (Nat.sub_le ..) (by omega) le_rfl (by omega),?_⟩
  rwa [←Nat.sub_sub]

def wide (N:Native G) (b x:ℕ) : ℕ := (b+900*G.graphDegree+1)*(x+900*axis N.poly 0+1)

set_option backward.isDefEq.respectTransparency true in
private theorem nullity (U:Submodule FX Jet) [Module.Finite FX U] (f:U→ₗ[FX] Equation) :
    finrank FX f.range + finrank FX f.ker = finrank FX U := by
  have ht := LinearMap.finrank_range_add_finrank_ker (K:=FX) (V:=↥U) (V₂:=Equation) f
  exact ht

theorem step (N:Native G) (gp:G.primitive) (dd:axis N.poly 1=d)
    (h:NativeWitnessBank.witnessed N {q} H) (hy:e≤axisDegree H 1)
    (lo:160≤d) (ok:t≤90000/d) (less:t<k)
    {V:Submodule FX Jet} [Module.Finite FX V] (w:Shelf q V b x d k t) :
    ∃ V':Submodule FX Jet, Module.Finite FX V' ∧ Shelf q V' b x d k (t+1) ∧
      finrank FX V ≤ wide N b x * bill d e k t + finrank FX V' := by
  let f:V→ₗ[FX] Equation :=(proj N (900-t)).comp V.subtype
  let ker:f.ker→ₗ[FX] Jet:=V.subtype.comp f.ker.subtype
  have ki : Function.Injective ker:=V.subtype_injective.comp f.ker.subtype_injective
  have dvd (p:f.ker) : N.poly∣ker p :=
    proj_zero N gp (w.shape p.val.val p.val.property).top (LinearMap.mem_ker.mp p.property)
  obtain ⟨g,inj,eq⟩:=quotient_map (V:=↥f.ker) ker ki N.primitive.ne_zero dvd
  have good (Q:Jet) (v:Q∈g.range) (nz:Q≠0) :
      d*(t+1)≤90000 ∧ Rows Q b (900-(t+1)) x (90000-d*(t+1)) ∧ OrderAt q Q (k-(t+1)) := by
    obtain ⟨p,rfl⟩:= v
    exact shrink N gp dd w _ (by rw [←eq];exact p.val.property) nz

  refine ⟨g.range,inferInstance,⟨?_,?_,fun P p n=>(good P p n).1⟩,?_⟩
  · intro P p
    by_cases pn:P=0
    · rw [pn];exact Rows.zero
    exact (good P p pn).2.1
  · intro P p
    by_cases pn:P=0
    · rw [pn];intro z m _;simp [fibreRow]
    exact (good P p pn).2.2
  · have ln : finrank FX f.range + finrank FX f.ker = finrank FX V :=
      nullity V f
    rw [←ln,LinearMap.finrank_range_of_inj inj]
    apply Nat.add_le_add_right
    have est:=proj_rank N gp h hy (Nat.sub_le ..) V w.shape w.ord
    rw [dd] at est
    have ts:t≤900:=ok.trans ((maxLevel lo).trans (by decide))
    have cap:d*t≤90000:=by
      rw [mul_comm];exact (Nat.le_div_iff_mul_le (by omega)).mp ok
    have dj:(900-t)*d+t*d=900*d:=by
      rw [←Nat.add_mul,Nat.sub_add_cancel ts]
    have eq:90000-d*t+(900-t)*d+1-e*(k-t)=bill d e k t:=by
      rw [Nat.mul_comm t d] at dj
      rw [bill,if_pos less,Nat.mul_assoc 2 d t];omega
    rw [eq] at est
    exact est

end Research6966.AxisWitness89
end

