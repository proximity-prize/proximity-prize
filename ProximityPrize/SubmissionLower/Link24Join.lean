import ProximityPrize.SubmissionLower.Link24Mass
import ProximityPrize.SubmissionLower.LowGlue

/-! The Join03 branch at a lower row. A single regular mark identifies
the geometric prime. Its fibre, height and witness do not use retention. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Join87 : ContactRegime87 := {tier := 0}

namespace Koala6979.Link24
noncomputable section

open MvPolynomial
open P1 (K)
open K1_13 (Geom Row extend atJet shape InBox indexDegree)
open K1_13_6 (GenericField GeoField separant toGeneric)
open Koala6978.Jet4.AlgGeo (liftRow totalDeriv cycleLength_self hasseDeriv hasseDeriv_map)
open Koala6978.Jet4.Subcase2b (height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bCore (mem_box4Submodule_iff shape4)
open Join03 (Messages Word mark Witness Retains Branch surfaceMass)
open Part26 (extendJets nativeMark)
open Proof04 (rowMap)
open scoped ENat Classical

variable {F:Row 3} {b j:ℕ} {S:Polynomial Geom} {s:Messages} {a:K} {w:Word}

theorem irreducible_of_lift (hi:Irreducible (liftRow F)):Irreducible F:=by
  let π:Row 4 →+* Row 3:=eval₂Hom C (Fin.lastCases 0 (fun i:Fin 3 => MvPolynomial.X i))
  have re:π.comp liftRow = RingHom.id (Row 3):=by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [π,liftRow]
    · intro i
      simp [π,liftRow]
  have unit (x:Row 3) (hx:IsUnit (liftRow x)):IsUnit x:=by
    have e:π (liftRow x) = x:=RingHom.congr_fun re x
    exact e ▸ hx.map π
  refine ⟨fun u => hi.not_isUnit (u.map liftRow),?_⟩
  intro x y he
  exact (hi.isUnit_or_isUnit (by rw [he,map_mul] :
    liftRow F = liftRow x * liftRow y)).imp (unit x) (unit y)

theorem regular_of_lift (hi:Irreducible (liftRow F)) (hc:F.totalDegree ≤ 358)
    (hd:atJet (pderiv 2 F) S ≠ 0):Regular F:=by
  refine ⟨irreducible_of_lift hi,?_,
    (F.degreeOf_le_totalDegree _).trans_lt (hc.trans_lt (by decide)),by decide⟩
  by_contra! he
  have he' :F.degreeOf 2 = 0:=Nat.eq_zero_of_le_zero he
  exact hd (by rw [pderiv_eq_zero_of_degreeOf_eq_zero he',atJet,map_zero])

theorem index_eq {n:ℕ} (x:Row n) :
    indexDegree x = weightedTotalDegree Fin.val x:=by
  have eq: (fun m:Fin n →₀ ℕ => m.sum (fun i a => i.val * a)) =
      fun m => m.weight Fin.val:=by
    funext m
    simp only [Finsupp.weight_apply,smul_eq_mul,Nat.mul_comm]
  exact congrArg (fun w => x.support.sup w) eq

theorem native_shape (x:Row 4):shape4 (rowMap x) = shape x:=by
  unfold shape4 shape
  rw [← weightedTotalDegree_one,Proof04.rowMap_wt,weightedTotalDegree_one,
    Proof04.rowMap_wt,index_eq,Proof04.rowMap_deg]

theorem flow_shape (hb:0 < b) (hj:2 ≤ j)
    (db:F.totalDegree ≤ b) (dj:indexDegree F ≤ j) :
    InBox (shape (totalDeriv F)) ⟨b,j+1,1⟩:=by
  rw [← native_shape]
  refine ⟨?_,?_,?_⟩
  · change (rowMap (totalDeriv F)).totalDegree ≤ b
    rw [← weightedTotalDegree_one]
    exact Proof04.flow_bound 1 b 0 (by simp) (fun _ => hb) F
      ((weightedTotalDegree_one F).le.trans db)
  · exact Proof04.flow_bound Fin.val j 1 (fun _ => le_rfl)
      (fun i => (Nat.le_of_lt_succ i.isLt).trans hj) F ((index_eq F).ge.trans dj)
  · change (rowMap (totalDeriv F)).degreeOf 3 ≤ 1
    rw [Proof04.flow_eq,Proof04.graphEq]
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ ((degreeOf_mul_le _ _ _).trans ?_))
    · exact (Proof04.deg_up _).le.trans (by decide)
    change (Proof04.up (rowMap (Proof04.slope F))).degreeOf (Fin.last 3) +
      (MvPolynomial.X (Fin.last 3):Part26.NativeJets).degreeOf (Fin.last 3) ≤ 1
    rw [Proof04.deg_up,degreeOf_X_self,zero_add]

theorem Regular.linear (h:Regular F) (hb:0 < b) (hj:2 ≤ j)
    (db:F.totalDegree ≤ b) (dj:indexDegree F ≤ j) :
    (shape (totalDeriv F)).t = 1:=by
  refine le_antisymm (flow_shape hb hj db dj).2.2 (Nat.one_le_iff_ne_zero.mpr ?_)
  intro e
  apply h.opened
  rw [← sep_flow,separant,pderiv_eq_zero_of_degreeOf_eq_zero
    (show (totalDeriv F).degreeOf 3 = 0 from e),map_zero]
  exact Ideal.zero_mem _

theorem Regular.witness (h:Regular F)
    (hb:0 < b) (ub:b ≤ 358) (hj:2 ≤ j) (uj:j ≤ 155)
    (db:F.totalDegree ≤ b) (dj:indexDegree F ≤ j)
    (hf:atJet F (extend (s a)) = 0) (hd:atJet (pderiv 2 F) (extend (s a)) ≠ 0) :
    Witness s a (component F):=by
  have box:=flow_shape hb hj db dj
  have mem:row₁ F ∈ component F:=h.minimal.le
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  refine ⟨h.assigned hf hd,row₁ F,⟨mem,mem_box4Submodule_iff.mpr ?_⟩,?_⟩
  · rw [row₁,native_shape]
    exact ⟨box.1.trans ub,box.2.1.trans (Nat.succ_le_succ uj),box.2.2.trans (by decide:1 ≤ 48)⟩
  · change pderiv 3 (row₁ F) ∉ (K1_13_6.markIdeal (extend (s a))).comap extendJets
    rw [Part26.mark_comap,pivot_eq,pivot_at]
    exact hd

theorem Regular.fibre (h:Regular F) (hz: (surface F).IsPrime) :
    (surface F).height = 2 ∧
    K1_13_6.cycleLength (((surface F).comap extendJets).map extendJets)
      (surface F) hz = 1:=by
  constructor
  · exact (height_comap_genToGeo_eq hz).symm.trans
      ((congrArg Ideal.height (over F)).trans h.height)
  · rw [over]
    exact @cycleLength_self _ _ _ hz

theorem Regular.branch_iff (h:Regular F) (hf:atJet F S = 0)
    (hd:atJet (pderiv 2 F) S ≠ 0) :
    Branch w (component F) ↔ Retains w (component F):=by
  refine ⟨Join03.Branch.retains,fun keep => ?_⟩
  have hz:=h.nonsplit hf hd
  obtain ⟨dim,len⟩:=h.fibre hz
  refine ⟨surface F,hz,over F,dim,len.trans_lt ?_,?_⟩
  · exact_mod_cast (by decide:1 < K1.p)
  intro r W hW
  have hv:=Part27.hasse_of_local h.minimal.isPrime (keep r W hW)
  rw [← Join14.extend_row]
  intro α hα
  change hasseDeriv α (MvPolynomial.map (algebraMap GenericField GeoField)
    (Part25.nativeRow W)) ∈ surface F
  rw [← hasseDeriv_map]
  exact (over F).ge (hv α hα)

/-- The retained list needs just this prime, independently of the number
of components of the unsaturated pair. -/
theorem Regular.join (h:Regular F) (keep:Retains w (component F))
    (hb:0 < b) (ub:b ≤ 358) (hj:2 ≤ j) (uj:j ≤ 155)
    (db:F.totalDegree ≤ b) (dj:indexDegree F ≤ j)
    (hf:atJet F (extend (s a)) = 0) (hd:atJet (pderiv 2 F) (extend (s a)) ≠ 0) :
    Branch w (component F) ∧ Witness s a (component F):=
  ⟨(h.branch_iff hf hd).mpr keep,h.witness hb ub hj uj db dj hf hd⟩

theorem Regular.mass_join (h:Regular F) (hb:0 < b) (j:ℕ) :
    let v:=plane hb (Nat.succ_pos j)
    let d:=Proof04.deg (row₀ F)
    let i:=Proof04.idx (row₀ F)
    let z:=Proof04.pol4 ![b,j+1] ![d,i] ![Proof04.deg (row₁ F),Proof04.idx (row₁ F)]
    (b:ℝ) * (min b (j+1):ℕ) ≤ surfaceMass hb j (component F) ∧
      surfaceMass hb j (component F) = term F v ∧ term F v ≤ z:=by
  have hp:Prime (row₀ F):=by
    rw [row₀,Proof04.rowMap_lift]
    exact Proof04.up_prime (Proof04.rowMap_prime h.irr h.top)
  have proper:row₁ F ∉ Ideal.span {row₀ F}:=by
    rw [row₀,row₁,Proof04.rowMap_lift,Proof04.flow_eq]
    exact Proof04.proper_graph _ h.proper
  have fit:=Part23.four.mem_box.mpr (Proof04.deg_four (row₁ F)).le
  have bound:= (Proof04.four_upper (Join03.direction_pos hb j) hp proper fit).of_le
    h.minimal.le
  dsimp only
  rw [h.term_eq]
  exact ⟨bound.at_delta _ (lower_four h hb (Nat.succ_pos j)),rfl,bound.delta_le⟩


end
end Koala6979.Link24
