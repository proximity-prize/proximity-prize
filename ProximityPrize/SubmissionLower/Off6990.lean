import ProximityPrize.SubmissionLower.GrossCount6990
/- Adapted from gunjoh001 8991a39f OffFirst under Apache-2.0. -/
set_option autoImplicit true
namespace Research6969.Off6990
noncomputable section
open K1 (K p)
open K1_14 (Jet Equation Seeds SeedBound FX graphEval atX jetAt)
open K1_14_3 (Surface Parent SeedField ProjectedProduct)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open Finset Polynomial
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

/-- The non-native word tariffs are valid on the exclusive quotient because
a label that is not a root of the global off-graph polynomial has an actual
on-graph parent. Counting the entire specialized off factor first also gives
the exact seed credit of the original full projection. -/
structure Parts {u del} {M:P1.ModelAt 34163 u del} {Γ} (F:P1.FamilyAt 179526 M Γ) (T:Finset K)
    (parents:Finset Surface) (G:Jet) (f H J:Equation) where
  onEq:Equation
  offLabels:Finset K
  onLabels:Finset K
  full_eq:f=J*onEq
  divides:onEq∣H
  nz:onEq≠0
  primitive:onEq.IsPrimitive
  separable:(onEq.map (algebraMap Seeds SeedField)).Separable
  degree:J.natDegree+onEq.natDegree=f.natDegree
  seed:K1_14_4.seedDegree J+K1_14_4.seedDegree onEq=K1_14_4.seedDegree f
  onSub:onLabels⊆T
  offSub:offLabels⊆T
  partition:onLabels.card+offLabels.card=T.card
  onRoots:∀z∈onLabels,(onEq.map (graphEval (M.label z))).eval (atX (F.scalar z))=0
  offRoots:∀z∈offLabels,(J.map (graphEval (M.label z))).eval (atX (F.scalar z))=0
  onSurface:∀z∈onLabels,∃q∈NearBook.owning G parents,Lower6960.Far6978RescueGeometry.OnSurface F q z

theorem parts {u del} {M:P1.ModelAt 34163 u del} {Γ} (F:P1.FamilyAt 179526 M Γ) {T:Finset K}
    (parents:Finset Surface) (G:Jet) {f H J:Equation} (full:JointProjection.Product parents f)
    (on:JointProjection.Product (NearBook.owning G parents) H) (off:JointProjection.Product (NearBook.outside G parents) J)
    (marks:∀z∈T,∃q∈parents,Lower6960.Far6978RescueGeometry.OnSurface F q z) : Nonempty (Parts F T parents G f H J) := by
  classical
  have union:NearBook.outside G parents∪NearBook.owning G parents=parents:=by
    ext q;simp only [NearBook.outside,NearBook.owning,mem_union,mem_filter];tauto
  obtain ⟨Q,eq,dvd,nz,deg,sep⟩:=JointProjection.exclusive off on (union ▸ full)
  let val (z:K):Equation→+*FX:=eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z))
  let B:=T.filter (fun z=>val z J=0)
  let A:=T\B
  have cap:B⊆T:=filter_subset _ _
  have aSub:A⊆T:=sdiff_subset
  have miss z (hz:z∈A):val z J≠0:=fun hit=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨aSub hz,hit⟩)
  have from_mark z (q:Surface) (atQ:Lower6960.Far6978RescueGeometry.OnSurface F q z) (s:Equation) (mem:C s∈q.asIdeal): val z s=0:=by
    simpa only [jetAt,Polynomial.eval₂_C,Polynomial.coe_eval₂RingHom,val] using atQ _ mem
  have root z (hz:z∈A): val z Q=0:=by
    obtain ⟨q,hq,atQ⟩:=marks z (aSub hz)
    have h:=from_mark z q atQ f (full.vanishes hq)
    rw [eq,map_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (miss z hz)
  have read (z) (q:Equation):val z q=(q.map (graphEval (M.label z))).eval (atX (F.scalar z)):=by simp [val,Polynomial.eval_map]
  refine ⟨⟨Q,B,A,eq,dvd,nz,(JointProjection.remainder on dvd).1,sep,deg,?_,aSub,cap,card_sdiff_add_card_eq_card cap,
    fun z hz=>(read z Q).symm.trans (root z hz),fun z hz=>(read z J).symm.trans (mem_filter.mp hz).2,?_⟩⟩
  · rw [eq,K1_14_4.seedDegree_mul off.primitive.ne_zero nz]
  · intro z hz
    obtain ⟨q,hq,atQ⟩:=marks z (aSub hz)
    by_cases owner:G∈q.asIdeal
    · exact ⟨q,mem_filter.mpr ⟨hq,owner⟩,atQ⟩
    · exact (miss z hz (from_mark z q atQ J (off.vanishes (mem_filter.mpr ⟨hq,owner⟩)))).elim

end
end Research6969.Off6990

namespace Koala6978.Band78A1.MiddlePacket6990
open K1 (K I p)
open K1_14 K1_14_3 Polynomial Finset
open K1_14_4 (seedDegree)
open Research6966 Research6969 Koala6978.ShaveS2Core
open Lower6960.Far6978RescueGeometry (Model Family)
set_option maxHeartbeats 2500000
theorem off_count {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {T : Finset K} {parents : Finset Surface} {G : Jet} {f H J : Equation}
    (S : Off6990.Parts F T parents G f H J)
    (sub : T ⊆ Γ) (geo : ∀ q ∈ parents, Parent q) (pr : ProjectedProduct parents f)
    (localW : LocalWidth parents) (hi : M.overhead.toNat ≤ 2619)
    (sc : seedDegree f ≤ 60000) (dg : J.natDegree ≤ 63)
    (off : JointProjection.Product (NearBook.outside G parents) J) :
    S.offLabels.card ≤ 2149680000 + regularL J.natDegree := by
  have jc : seedDegree J ≤ 60000 := (Nat.le_add_right _ _).trans (S.seed.le.trans sc)
  have sep : (J.map (algebraMap Seeds SeedField)).Separable := by
    rcases off with p | ⟨_,rfl⟩
    · exact p.separable
    · simp
  have dvd : J ∣ f := ⟨_,S.full_eq⟩
  have cost := recursive_pay (F:=F) 0 regularL 63 le_rfl regular_add hi _ (S.offSub.trans sub)
    off.primitive sep dg le_rfl jc
    (fun H d ir => regular_cost _ _ (factor_width geo pr localW (d.trans dvd) ir)) S.offRoots
  have pad : (0+coeffP 63)*60000 + 2*63^2 ≤ 2149680000 := by decide +kernel
  have sm := Nat.mul_le_mul_left (0+coeffP 63) jc
  have sq := Nat.pow_le_pow_left dg 2
  omega
#print axioms off_count
end Koala6978.Band78A1.MiddlePacket6990
