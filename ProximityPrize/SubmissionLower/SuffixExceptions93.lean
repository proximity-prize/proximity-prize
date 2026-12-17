/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixRows93
import ProximityPrize.SubmissionLower.SuffixCommon93
import ProximityPrize.SubmissionLower.H4CommonSuffix93
import ProximityPrize.SubmissionLower.Piece93
import ProximityPrize.SubmissionLower.NativeAffineShave6978

/-!
The marked exceptional sets are the zeros of the actual prepared common
factors. This ports the classification and affine payment from private
MiddleDispatch6990 and gunjoh001 8991a39f (Apache-2.0).
Codex GPT-6 integration lane.
-/
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixRows93
noncomputable section
open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet Seeds Equation atX graphEval jetAt)
open K1_14_1 (CRTLift PoleData)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree seedDegree_le)
open K1_14_3 (Surface)
open H4Late93 (Model Family word)
open Koala6993.Middle93 (Piece)
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

def exceptionCap : Fin 5 → Fin 7 → ℕ := ![
  SuffixCommon93.cap 0, SuffixCommon93.cap 1, SuffixCommon93.cap 2,
  SuffixCommon93.cap 3, H4CommonSuffix93.cap]

def exceptionMarks (R : Rows F Crt) (k : Fin 5) : Finset K :=
  Γ.filter (fun z => jetAt (R.exception k) (M.label z) (F.scalar z) = 0)

def activeExceptions (R : Rows F Crt) (k : Fin 5) : Finset K :=
  if k = 0 then ∅ else exceptionMarks R k

theorem exception_cover (R : Rows F Crt) :
    Γ \ R.marks ⊆ (univ : Finset (Fin 5)).biUnion (activeExceptions R) := by
  intro z hz
  obtain ⟨mem,out⟩ := mem_sdiff.mp hz
  have fail : ¬ ∀ k, k ≠ 0 → jetAt (R.exception k) (M.label z) (F.scalar z) ≠ 0 :=
    fun h => out (mem_filter.mpr ⟨mem,h⟩)
  push Not at fail
  obtain ⟨k,live,root⟩ := fail
  refine mem_biUnion.mpr ⟨k,mem_univ _,?_⟩
  rw [activeExceptions,if_neg live]
  exact mem_filter.mpr ⟨mem,root⟩

structure ExceptionGeometry (R : Rows F Crt) (k : Fin 5) (a : Fin 7) : Prop where
  irreducible : Irreducible (R.exception k)
  slope : (R.exception k).natDegree = 1
  grade : jetDegree (R.exception k) = a.val + 1
  positive : 0 < seedDegree (R.exception k)
  width : seedDegree (R.exception k) ≤ exceptionCap k a

theorem exception_geometry (R : Rows F Crt) (k : Fin 5)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669) :
    R.exception k = 1 ∨ ∃ a : Fin 7, ExceptionGeometry R k a := by
  rcases (R.slot k).kind with unit | ⟨irr,slope,uses,div⟩
  · exact Or.inl unit
  have dims : (R.exception k).natDegree = 1 ∧ 1 ≤ jetDegree (R.exception k) ∧
      jetDegree (R.exception k) ≤ 7 ∧ 1 ≤ seedDegree (R.exception k) := by
    fin_cases k
    · exact SuffixHelper93.common_caps 0 Crt (word M) lo hi irr uses slope div
    · exact SuffixHelper93.common_caps 1 Crt (word M) lo hi irr uses slope div
    · exact SuffixHelper93.common_caps 2 Crt (word M) lo hi irr uses slope div
    · exact SuffixHelper93.common_caps 3 Crt (word M) lo hi irr uses slope div
    · exact H4Helper93.common_caps Crt (word M) (by omega) hi irr uses slope div
  let a : Fin 7 := ⟨jetDegree (R.exception k) - 1,by omega⟩
  have grade : jetDegree (R.exception k) = a.val + 1 := by dsimp [a]; omega
  refine Or.inr ⟨a,irr,dims.1,grade,dims.2.2.2,?_⟩
  fin_cases k
  · exact SuffixCommon93.common_bound Crt (word M) 0 a lo hi irr uses slope div grade
  · exact SuffixCommon93.common_bound Crt (word M) 1 a lo hi irr uses slope div grade
  · exact SuffixCommon93.common_bound Crt (word M) 2 a lo hi irr uses slope div grade
  · exact SuffixCommon93.common_bound Crt (word M) 3 a lo hi irr uses slope div grade
  · exact H4CommonSuffix93.common_bound Crt (word M) lo hi irr uses slope div a grade

theorem exception_affine_count (R : Rows F Crt) (k : Fin 5)
    (hi : M.overhead.toNat ≤ 2669) {a : Fin 7} (geom : ExceptionGeometry R k a)
    (linear : a.val = 0) (w : ℕ) (small : w < p) (bound : seedDegree (R.exception k) ≤ w) :
    (exceptionMarks R k).card ≤ Koala6978.NativeAffineShave.tightAffineFee 179506 133740 w := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
  let G := R.exception k
  let T := exceptionMarks R k
  obtain ⟨graph,N,gp,eq,deg⟩ := Research6969.HelperGraph.of_prime geom.irreducible.prime geom.slope
  let ev (z : K) := eval₂RingHom (eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z)))
    (atX (F.scalar z).derivative)
  let q (z : K) : Surface := ⟨RingHom.ker (ev z),RingHom.ker_isPrime _⟩
  have own : Research6966.NativeAffineRows.Owned F T (T.image q) N := by
    intro z hz
    refine ⟨q z,mem_image.mpr ⟨z,hz,rfl⟩,?_,fun _ h => h⟩
    rw [eq]
    exact (mem_filter.mp hz).2
  have fit j i : (N.poly.coeff j).coeff i ∈ MvPolynomial.restrictWeightAtMost (fun _ => 1) w := by
    rw [eq]
    apply MvPolynomial.mem_restrictWeightAtMost.mpr
    intro m hm
    rw [← Finsupp.degree_eq_weight_one]
    exact (MvPolynomial.le_totalDegree hm).trans ((seedDegree_le G w).mp bound j i)
  have degree : jetDegree G = 1 := by simpa [G,linear] using geom.grade
  exact Koala6978.NativeAffineShave.price_floor_tight F (filter_subset _ _) N gp
    (deg.trans degree) w fit small 133740 (by omega) (by decide) (by decide) (by decide) own

theorem exception_piece_of_menu (R : Rows F Crt) (k : Fin 5)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669) {f : ℕ}
    (menu : ∀ a : Fin 7, ExceptionGeometry R k a →
      ∃ v e : ℕ, e ≤ 235 ∧ v ≤ 2566 ∧ Nonempty (Piece F Crt (word M) (exceptionMarks R k) f e v)) :
    ∃ v e : ℕ, e ≤ 235 ∧ v ≤ 2566 ∧ Nonempty (Piece F Crt (word M) (exceptionMarks R k) f e v) := by
  rcases exception_geometry R k lo hi with unit | ⟨a,geom⟩
  · exact ⟨0,0,by decide,by decide,⟨Piece.of_card (by simp [exceptionMarks,unit,jetAt])⟩⟩
  · exact menu a geom

#print axioms exception_cover
#print axioms exception_geometry
#print axioms exception_affine_count
#print axioms exception_piece_of_menu
end
end Koala6978.Band78A1.SuffixRows93
