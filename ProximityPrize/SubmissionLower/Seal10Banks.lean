import ProximityPrize.SubmissionLower.Oct86Aux
import ProximityPrize.SubmissionLower.MiscMomFast
import ProximityPrize.SubmissionLower.R6960ExceptionalStage
import ProximityPrize.SubmissionLower.Far6978Chart
import ProximityPrize.SubmissionLower.Z6969Pack0520

set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
namespace Koala6980.Solve09
open P1_7_1_3 (blockEstimate)
set_option maxHeartbeats 3500000
private theorem offset_block (s n total : ℕ)
    (check : Nat.beq (MiscMom.lp (fun i => MiscMom.offF 2921 644 (Nat.add s i)) n) total = true) :
    blockEstimate 2921 644 s n = total := by
  have eq := MiscMom.lp_eq (fun i => MiscMom.offF 2921 644 (Nat.add s i))
    (fun i => P1_7_1_3.offsetEstimate 2921 644 (s+i))
    (fun i => MiscMom.offF_eq 2921 644 (s+i)) n
  exact eq.symm.trans (Nat.eq_of_beq_eq_true check)

private theorem pole₁ : blockEstimate 2921 644 644 900 = 268059341095 :=
  offset_block 644 900 268059341095 (by decide +kernel)
private theorem pole₂ : blockEstimate 2921 644 1544 900 = 899071337250 :=
  offset_block 1544 900 899071337250 (by decide +kernel)
private theorem pole₃ : blockEstimate 2921 644 2444 900 = 725773351403 :=
  offset_block 2444 900 725773351403 (by decide +kernel)
private theorem pole₄ : blockEstimate 2921 644 3344 865 = 135821596008 :=
  offset_block 3344 865 135821596008 (by decide +kernel)

theorem middle_moment : P1_7_1_3.momentEstimate 2921 644 = 2028725625756 :=
  P1_7_1_3_2.moment_from_blocks (B := 2921) (J := 644) (total := 2028725625756)
    [(900,268059341095), (900,899071337250), (900,725773351403), (865,135821596008)]
    ⟨pole₁, pole₂, pole₃, pole₄, trivial⟩ (by decide) (by decide)

#print axioms middle_moment
#print axioms P3_7_1.checked
end Koala6980.Solve09

/-! Only grades with full physical width occur in the middle supply.
The triangular part and the constant-width tail suffice. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false
namespace Koala6980.Solve09
open Finset K1_14
private def trianglePart (stop n w : ℕ) : ℕ :=
  let moment := n*(n+1)*(n+2)
  (3*stop*(n+1)*(n+2)+moment-2*w*moment)/6

private def tailPart (stop n r J w : ℕ) : ℕ :=
  let length := r-n
  (length*(2*stop*(J+1)+J*(J+1))-w*(J+1)*(r+n+1)*length)/2

private theorem row_scaled (stop q J w : ℕ) (live : w*q ≤ stop) :
    2*(∑ j ∈ range (J+1), (stop+j-w*q))+2*w*q*(J+1) =
      2*stop*(J+1)+J*(J+1) := by
  have move (j : ℕ) : stop+j-w*q = (stop-w*q)+j := by omega
  simp_rw [move]
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have hs := sum_range_id_mul_two (J+1)
  rw [Nat.add_sub_cancel] at hs
  have ht := Nat.sub_add_cancel live
  nlinarith only [hs, congrArg (fun x => 2*(J+1)*x) ht]

private theorem triangle_scaled (stop n w : ℕ) (live : w*n ≤ stop) :
    6*(∑ q ∈ range (n+1), ∑ j ∈ range (q+1), (stop+j-w*q))+2*w*n*(n+1)*(n+2) =
      3*stop*(n+1)*(n+2)+n*(n+1)*(n+2) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ]
    have prev := ih ((Nat.mul_le_mul_left w (Nat.le_succ n)).trans live)
    have row := row_scaled stop (n+1) (n+1) w live
    nlinarith only [prev, congrArg (3*·) row]

private theorem triangle_eq (stop n w : ℕ) (live : w*n ≤ stop) :
    (∑ q ∈ range (n+1), ∑ j ∈ range (q+1), (stop+j-w*q)) = trianglePart stop n w := by
  have eq := triangle_scaled stop n w live
  unfold trianglePart
  dsimp only
  rw [show 2*w*(n*(n+1)*(n+2)) = 2*w*n*(n+1)*(n+2) by ring, ← eq,
    Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]

private theorem tail_scaled (stop n count J w : ℕ) (live : w*(n+count) ≤ stop) :
    2*(∑ i ∈ range count, ∑ j ∈ range (J+1), (stop+j-w*(n+1+i)))+
      w*(J+1)*(2*n+count+1)*count = count*(2*stop*(J+1)+J*(J+1)) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [sum_range_succ]
    have prev := ih ((Nat.mul_le_mul_left w (Nat.add_le_add_left (Nat.le_succ count) n)).trans live)
    have flip : n+(count+1)=n+1+count := by omega
    have row := row_scaled stop (n+1+count) J w (flip ▸ live)
    nlinarith only [prev,row]

private theorem tail_eq (stop n r J w : ℕ) (nr : n ≤ r) (live : w*r ≤ stop) :
    (∑ q ∈ Ico (n+1) (r+1), ∑ j ∈ range (J+1), (stop+j-w*q)) =
      tailPart stop n r J w := by
  rw [sum_Ico_eq_sum_range, show r+1-(n+1)=r-n by omega]
  have live' : w*(n+(r-n)) ≤ stop := by rwa [Nat.add_sub_of_le nr]
  have eq := tail_scaled stop n (r-n) J w live'
  have h := (show 2*n+(r-n)+1=r+n+1 by omega)
  rw [h] at eq
  unfold tailPart
  dsimp only
  rw [← eq, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem full_volume (s : Shape) {«Z» w : ℕ} (fit : s.J ≤ s.B) (wide : s.B*w < «Z») :
    (3*«Z»*(s.J+1)*(s.J+2)+s.J*(s.J+1)*(s.J+2)-2*w*(s.J*(s.J+1)*(s.J+2)))/6 +
    ((s.B-s.J)*(2*«Z»*(s.J+1)+s.J*(s.J+1))-w*(s.J+1)*(s.B+s.J+1)*(s.B-s.J))/2 =
      shapeSum s (fun q j => «Z»+j-q*w) := by
  have live : w*s.B ≤ «Z» := by rw [Nat.mul_comm]; exact wide.le
  change trianglePart «Z» s.J w + tailPart «Z» s.J s.B s.J w = _
  rw [← triangle_eq «Z» s.J w ((Nat.mul_le_mul_left w fit).trans live),
    ← tail_eq «Z» s.J s.B s.J w fit live]
  unfold shapeSum
  rw [← sum_range_add_sum_Ico _ (Nat.succ_le_succ fit)]
  congr 1
  · apply sum_congr rfl
    intro q hq
    rw [min_eq_left (Nat.le_of_lt_succ (mem_range.mp hq))]
    simp only [Nat.mul_comm w q]
  · apply sum_congr rfl
    intro q hq
    rw [min_eq_right (Nat.le_of_succ_le (mem_Ico.mp hq).1)]
    simp only [Nat.mul_comm w q]

#print axioms full_volume
end Koala6980.Solve09

/-! Upper bound for multiples in a bank. The leading restriction on the
physical width can be dropped because layerLoss only counts jet positions.
This also avoids the raw specialization and its positivity assumptions. -/
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false
namespace Koala6980.Solve09
noncomputable section
open K1_14 (Shape Jet Equation Seeds FX triangle)
open K1_14_3 (RowCaps)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open Polynomial Finset
open scoped BigOperators Classical
open K1_14_2_1_2 (seed_finrank)

/-- The exponent is forced by all translates of the same row. -/
theorem forced {h «Z» W : ℕ} {s : Shape} (hp : 0 < h) (hw : W < «Z»)
    {G R : Jet} (irr : Irreducible G) (seeded : UsesSeed G)
    (nz : R ≠ 0) (cap : RowCaps R s) (small : s.U < K1.p)
    (shifts : ∀ (i : Fin 2) a, W + 2*h*a ≤ «Z»-1 → G ∣ K1_14.seedHasse i a R) :
    G^((«Z»-1-W)/(2*h)+1) ∣ R := by
  apply P1_7_4_1.hasse_power irr seeded nz cap small
  intro i a ha
  apply shifts
  have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < 2*h)).mp ha
  rw [Nat.mul_comm a] at hmul
  omega

def positions (s : Shape) (F : Jet) : Finset (ℕ × ℕ) :=
  ((range (s.B+1)).product (range (s.J+1))).filter fun a =>
    a.1 + a.2 + jetDegree F ≤ s.B ∧ a.2 + F.natDegree ≤ s.J

theorem quotient_rank (s : Shape) (V : Submodule FX Jet) (F : Jet)
    (nf : F ≠ 0) (dvd : ∀ R ∈ V, F ∣ R) (caps : ∀ R ∈ V, RowCaps R s) :
    Module.finrank FX V ≤ (positions s F).card * triangle (s.U-seedDegree F) := by
  classical
  let U := V.comap (Algebra.lmul FX Jet F)
  let mulF : U →ₗ[FX] V := (((Algebra.lmul FX Jet F).comp U.subtype).codRestrict V
    (fun Q=>Q.property))
  have eqv : Function.Bijective mulF := by
    constructor
    · intro x y he
      exact Subtype.ext (mul_left_cancel₀ nf (congrArg Subtype.val he))
    · intro x
      obtain ⟨y,hy⟩:=dvd x x.property
      exact ⟨⟨y,by change F*y∈V; rw [←hy]; exact x.property⟩, Subtype.ext hy.symm⟩
  have cdeg (Q : U) : seedDegree (Q : Jet)≤s.U-seedDegree F := by
    by_cases zero : (Q : Jet)=0
    · simp [zero,seedDegree]
    have hp : seedDegree (F*(Q : Jet))≤s.U := by
      apply (seedDegree_le ..).2
      intro j i
      by_cases z : (((F*(Q : Jet)).coeff j).coeff i)=0
      · simp [z]
      exact (caps _ Q.property j i z).2.2
    rw [seedDegree_mul nf zero] at hp
    omega
  let T := MvPolynomial.restrictTotalDegree (Fin 2) FX (s.U-seedDegree F)
  let S := positions s F
  let coord (a : S) : U →ₗ[FX] Seeds :=
    (((lcoeff Seeds a.val.1).restrictScalars FX).comp
      ((lcoeff Equation a.val.2).restrictScalars FX)).comp U.subtype
  let proj : U →ₗ[FX] (S→T) := LinearMap.pi fun a => (coord a).codRestrict T (fun Q =>
    (MvPolynomial.mem_restrictTotalDegree ..).2 ((seedDegree_le ..).1 (cdeg Q) a.val.2 a.val.1))
  have hz : ∀ Q : U, proj Q=0 → Q=0 := by
    intro Q z
    apply Subtype.ext
    by_contra bad
    have nq : (Q : Jet)≠0 := bad
    let j := (Q : Jet).natDegree
    let i := (Q : Jet).leadingCoeff.natDegree
    have coeff : (((Q : Jet).coeff j).coeff i)≠0 := by
      dsimp only [i,j]
      rw [coeff_natDegree,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nq)
    have jq := (jetDegree_le (Q : Jet) _).1 le_rfl j i coeff
    have total : jetDegree (F*(Q : Jet))≤s.B := (jetDegree_le ..).2 (fun v y ne=>(caps _ Q.property v y ne).1)
    rw [jetDegree_mul nf nq] at total
    have nd : (F*(Q : Jet)).natDegree≤s.J := by
      let R := F*(Q : Jet)
      have hn : R≠0 := mul_ne_zero nf nq
      apply (caps R Q.property R.natDegree R.leadingCoeff.natDegree ?_).2.1
      rw [coeff_natDegree,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn)
    rw [natDegree_mul nf nq] at nd
    have mem : (i,j)∈S := by
      have hi : i + j + jetDegree F ≤ s.B := by omega
      have hj : j + F.natDegree ≤ s.J := by dsimp only [j]; omega
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, hi, hj⟩
    have witness := congrArg (fun f : S→T => ((f ⟨(i,j),mem⟩ : T) : Seeds)) z
    exact coeff witness
  have inj : Function.Injective proj := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub,hxy]
    ext a
    exact sub_self _
  let eq := LinearEquiv.ofBijective mulF eqv
  rw [←eq.finrank_eq]
  calc _ ≤ Module.finrank FX (S→T) := LinearMap.finrank_le_finrank_of_injective inj
       _ = _ := by
          let : Module.Free FX T := Module.Free.of_basis (MvPolynomial.basisRestrictSupport FX _)
          rw [Module.finrank_pi_fintype FX (M:=fun _ : S=>T)]
          simp [T,S,seed_finrank]

#print axioms forced
#print axioms quotient_rank
#print axioms Lower6960.HelperSource.crt_rank_floor
end
end Koala6980.Solve09

/-! Allocation 01. The common adjacent chart and the first-order banks for
the middle interval. The total seed bound is applied to the same quotient
as the ordinate bound. No physical order-two bank is needed here. -/

namespace Koala6980.Solve09
open Polynomial Finset Research6966
open K1_14 (Equation Jet SeedBound)
open K1_14_4 (seedView seedDegree seedDegree_le_iff)

theorem cleared_bound (A B:Equation) (Q:Jet) (J U u:ℕ)
    (ay:SeedBound A u) (byDeg:SeedBound B u) (degree:Q.natDegree≤J)
    (caps:∀ j,SeedBound (Q.coeff j) U) :
    seedDegree (TerminalProjection.cleared A B Q J)≤U+J*u := by
  have a: (seedView A).totalDegree≤u:=(seedDegree_le_iff ..).mpr ay
  have b: (seedView B).totalDegree≤u:=(seedDegree_le_iff ..).mpr byDeg
  unfold seedDegree TerminalProjection.cleared
  rw [Polynomial.sum_def,map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  have bound:j≤J:=(le_natDegree_of_mem_supp j hj).trans degree
  have row:(seedView (Q.coeff j)).totalDegree≤U:=(seedDegree_le_iff ..).mpr (caps j)
  rw [map_mul,map_mul,map_pow,map_pow]
  calc _ ≤ ((seedView (Q.coeff j)).totalDegree+(seedView B^j).totalDegree)+
        (seedView A^(J-j)).totalDegree :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _)
    _ ≤ (U+j*u)+(J-j)*u :=
      Nat.add_le_add (Nat.add_le_add row ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ b)))
        ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ a))
    _ = _ := by rw [Nat.add_assoc,←Nat.add_mul,Nat.add_sub_of_le bound]

#print axioms cleared_bound
end Koala6980.Solve09

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Part29
noncomputable section

open K1 (I K p node)
open K1_14 (Shape Jet Equation FX L liftPoly triangle shapeSum jetAt atX)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated evaluated_mono evaluated_shape)
open K1_14_2 (jetMarkHom UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree seedDegree_le)
open Lower6960.DifferentialContact (Native)
open Lower6960.HelperSource (cutoffCount)
open scoped BigOperators Classical

abbrev Model (u : P1.Words) (del : Finset I) := P1.ModelAt 34163 u del
abbrev Family {u : P1.Words} {del : Finset I} (M : Model u del) (Γ : Finset K) :=
  P1.FamilyAt 179526 M Γ

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ T : Finset K}

def word (M : Model u del) : I → L := fun i => algebraMap K L (M.word i)

theorem label_injective (M : Model u del) : Function.Injective M.label :=
  fun _ _ e => sub_left_inj.mp e

theorem scalar_degree (F : Family M Γ) (γ : K) (hγ : γ ∈ Γ) :
    (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat := by
  rcases (F.mark γ hγ).scalar_degree with hz | hd
  · simp [hz]
  · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hd
    omega

theorem subset_word (F : Family M Γ) (sub : T ⊆ Γ) {A d : ℕ}
    (ha : A ≤ 179526) (hd : 131071 + M.overhead.toNat ≤ d) :
    RetainedShortening.Word A d M.word F.scalar T where
  distinct := F.distinct.mono sub
  degree γ hγ := (scalar_degree F γ (sub hγ)).trans hd
  hits γ hγ :=
    let m := F.mark γ (sub hγ)
    ⟨m.bad.support, ha.trans m.bad.agreement, m.scalar_hits⟩

theorem lifted_degree (F : Family M Γ) (γ : K) (hγ : γ ∈ Γ) :
    (liftPoly (F.scalar γ)).natDegree ≤ 131071 + M.overhead.toNat :=
  Polynomial.natDegree_map_le.trans (scalar_degree F γ hγ)

theorem lifted_hits (F : Family M Γ) (γ : K) (hγ : γ ∈ Γ) :
    ∀ i ∈ (F.mark γ hγ).bad.support, (liftPoly (F.scalar γ)).eval (nodeL i) = word M i := by
  intro i hi
  unfold liftPoly nodeL word
  rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits i hi]

/-- Choose this once for the full family. The same two pole blocks, lift and
word are then available on every subset and at either agreement. -/
structure Chart (F : Family M Γ) where
  poles : PoleData M.overhead.toNat
  crt : CRTLift poles
  regular : ∀ j i, (poles.block j).eval (nodeL i) ≠ 0
  residues : ∀ γ ∈ Γ, MarkResidues poles (M.label γ) (F.scalar γ)

theorem chart_exists (F : Family M Γ) : Nonempty (Chart F) := by
  obtain ⟨D, ⟨C⟩, hn, hr⟩ := Lower6960.Far6978PoleChart.of_family M F
  exact ⟨⟨D, C, hn, hr⟩⟩

variable {F : Family M Γ}

theorem Chart.native (c : Chart F) {A W r : ℕ} {s : Shape} {P : Jet}
    (ha : A ≤ 179526) (inside : P ∈ evaluated c.crt (word M) s W)
    (width : W + 2 * M.overhead.toNat * r < s.m * A) (γ : K) (hγ : γ ∈ Γ) :
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (r+1) P :=
  Lower6960.PrefixRows.contact_of_crt c.crt (word M) s P inside width c.regular
    (M.label γ) (F.scalar γ) (c.residues γ hγ) (lifted_degree F γ hγ)
    (F.mark γ hγ).bad.support (ha.trans (F.mark γ hγ).bad.agreement) (lifted_hits F γ hγ)

section FirstOrder
open P1_7 (Bank debit)
open P3_7_1 (BankOK)

/-- Total width before the node and pole losses. The two terms count
grades up through J and grades strictly above J, respectively. -/
def fullVolume (B J «Z» w : ℕ) : ℕ :=
  (3*«Z»*(J+1)*(J+2) + J*(J+1)*(J+2) - 2*w*(J*(J+1)*(J+2)))/6 +
  ((B-J)*(2*«Z»*(J+1)+J*(J+1)) - w*(J+1)*(B+J+1)*(B-J))/2

theorem fullVolume_eq (s : Shape) {«Z» w : ℕ} (fit : s.J ≤ s.B)
    (narrow : s.J < w) (wide : s.B*w < «Z») :
    fullVolume s.B s.J «Z» w = shapeSum s (fun q j => «Z»+j-q*w) := by
  exact Koala6980.Solve09.full_volume s fit wide

private theorem raw_width {s : Shape} {«Z» h : ℕ} (wide : s.B * (131071-h) < «Z») :
    K1_14_1.rawWidthCond h s («Z»-1) := by
  intro q hq j _
  have := Nat.mul_le_mul_right (131071-h) hq
  omega

/-- Triangular supply, with the explicit closed volume. No agreement
constant is embedded in the calculation of «Z». -/
theorem triangle_rank {h «Z» : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L)
    (b : Bank) (ok : BankOK b) (hp : 0 < h) (fit : b.shape.J ≤ b.shape.B)
    (narrow : b.shape.J < 131071-h) (wide : b.shape.B * (131071-h) < «Z») :
    triangle b.shape.U * fullVolume b.shape.B b.shape.J «Z» (131071-h) ≤
      debit h b + ∑ W ∈ Finset.range «Z», Module.finrank FX (evaluated Crt w b.shape W) := by
  have floor := Lower6960.HelperSource.crt_rank_floor Crt w b hp (by omega)
    ok.nodes ok.moment.1 ok.moment.2 («Z»-1) (raw_width (s := b.shape) wide)
  unfold K1_14_1.rawVolumeAt at floor
  rw [show «Z»-1+1 = «Z» by omega] at floor
  rw [fullVolume_eq b.shape fit narrow wide]
  exact floor

open Research6969.PhysicalWindow (Request Cover covered)

abbrev thirdRequest (b : Bank) (r a d v : ℕ) : Request := ⟨b,r,a,d,0,v⟩

def Surplus (b : Bank) (h «Z» a d v : ℕ) : Prop :=
  ∃ r y : ℕ, «Z» = (thirdRequest b r a d v).top h ∧ y ≤ b.shape.U ∧
    Oct86.Margin (thirdRequest b r a d v) y y h

theorem certified (b : Bank) (r a d v y : ℕ) (ends : List ℕ)
    (yu : y ≤ b.shape.U) (hn : b.shape.J < 131071-3017) (hd : 0 < d)
    (checked : Cover (Oct86.Check (thirdRequest b r a d v) y y) 3017 2600 ends)
    {h : ℕ} (lo : 2600 ≤ h) (hi : h ≤ 3017) :
    Surplus b h (cutoffCount b.shape 179526 h r) a d v := by
  obtain ⟨l,u,lh,hu,ul,ck⟩ := covered checked lo hi
  refine ⟨r,y,rfl,yu,?_⟩
  exact Oct86.positive (thirdRequest b r a d v) y y (by omega) lh hu
    (hn.trans_le (Nat.sub_le_sub_left ul _)) hd ck

/-- A positive margin gives a nonzero row and the reserved order on every
mark, including marks outside any subset subsequently selected. -/
theorem Chart.free_row (c : Chart F) (b : Bank) (ok : BankOK b) {A r : ℕ}
    (ha : A ≤ 179526) (hp : 0 < M.overhead.toNat) (fit : b.shape.J ≤ b.shape.B)
    (narrow : b.shape.J < 131071-M.overhead.toNat)
    (wide : Lower6960.HelperSource.WidthGuard b A M.overhead.toNat r)
    {a d v : ℕ}
    (positive : Surplus b M.overhead.toNat (cutoffCount b.shape A M.overhead.toNat r) a d v) :
    ∃ P ∈ evaluated c.crt (word M) b.shape (cutoffCount b.shape A M.overhead.toNat r-1),
      P ≠ 0 ∧ K1_14_3.RowCaps P b.shape ∧
        ∀ γ ∈ Γ, Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (r+1) P := by
  obtain ⟨r',y,eq,yu,margin⟩ := positive
  let q := thirdRequest b r' a d v
  have hw : b.shape.B * (131071 - M.overhead.toNat) < q.top M.overhead.toNat :=
    lt_of_lt_of_eq wide eq
  obtain ⟨P,mem',ne⟩ := Oct86.exists_single q y y le_rfl yu 0 hp (by omega)
    c.crt (word M) ok hw margin
  have mem : P ∈ evaluated c.crt (word M) b.shape (cutoffCount b.shape A M.overhead.toNat r-1) := by
    rw [eq]
    exact KoalaRect.rectEvaluated_le c.crt (word M) _ _ _ mem'
  exact ⟨P, mem, ne, evaluated_shape c.crt (word M) mem,
    c.native ha mem (Lower6960.FreeSource.buffered_fit b A _ r wide)⟩

def middle : Bank := ⟨⟨2103,2921,644,352000⟩,282967413882880,2028725625756⟩

set_option maxHeartbeats 4000000 in
theorem middle_ok : BankOK middle := by
  have hm : P1_7_1_3.momentEstimate 2921 644 = 2028725625756 :=
    Koala6980.Solve09.middle_moment
  exact P3_7_1.checked middle rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) hm

open Koala6980.Solve09 (quotient_rank forced)
open K1_14_2_2_2_1 (rowCaps_iff seedDegree_mul jetDegree_mul)
open Finset

/-- Number of pairs of nonnegative exponents of total degree < b and
slope degree < j. Either exclusive bound may be zero. -/
def jetSlots (b j : ℕ) : ℕ :=
  let n := min b j
  n*b - n*(n-1)/2

theorem jetSlots_eq (b j : ℕ) :
    (Research6966.PadeRank.positions b j).card = jetSlots b j := by
  have hcard : (Research6966.PadeRank.positions b j).card =
      ∑ v ∈ range j, (b-v) := by
    rw [Research6966.PadeRank.positions, card_filter, sum_product]
    apply sum_congr rfl
    intro v _
    change (∑ i ∈ range b, if v+i < b then 1 else 0) = b-v
    rw [← card_filter]
    have eq : (range b).filter (fun i => v+i < b) = range (b-v) := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [eq, card_range]
  let n := min b j
  have cut : (∑ v ∈ range n, (b-v)) = ∑ v ∈ range j, (b-v) := by
    apply sum_subset (range_mono (min_le_right b j))
    intro v hv hn
    simp only [mem_range, n] at hv hn
    omega
  have total : (∑ v ∈ range n, (b-v)) + (∑ v ∈ range n, v) = n*b := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ range n, b := sum_congr rfl fun v hv =>
        Nat.sub_add_cancel ((mem_range.mp hv).le.trans (min_le_left _ _))
      _ = n*b := by simp
  rw [sum_range_id] at total
  rw [hcard, ← cut]
  change (∑ v ∈ range n, (b-v)) = n*b - n*(n-1)/2
  have comm := Nat.mul_comm n (n-1)
  omega

def layerLoss (s : Shape) (a d v k : ℕ) : ℕ :=
  jetSlots (s.B+1-k*a) (s.J+1-k*d) * K1_14.slots s.U (k*v)

def avoidLoss (s : Shape) (a d v : ℕ) : ℕ :=
  ∑ i ∈ range s.J, layerLoss s a d v (i+1)

private theorem layer_empty (s : Shape) {a d v i : ℕ} (hd : 0 < d) (hi : s.J ≤ i) :
    layerLoss s a d v (i+1) = 0 := by
  have hd' : s.J+1 ≤ (i+1)*d :=
    (Nat.succ_le_succ hi).trans (by simpa using Nat.mul_le_mul_left (i+1) hd)
  simp [layerLoss, Nat.sub_eq_zero_of_le hd', jetSlots]

/-- A power of a common divisor reduces all three caps, even when
the slope degree of the divisor is larger than its lower bound. -/
theorem quotient_layer {h W k a d v : ℕ} {D : PoleData h}
    (Crt : CRTLift D) (w : I → L) (s : Shape) (hp : 0 < h) (hi : h ≤ 131070)
    {G : Jet} (nz : G ≠ 0) (ja : a ≤ jetDegree G) (sd : d ≤ G.natDegree)
    (sv : v ≤ seedDegree G) (force : ∀ R ∈ evaluated Crt w s W, G^k ∣ R) :
    Module.finrank FX (evaluated Crt w s W) ≤ layerLoss s a d v k := by
  have ju : k*v ≤ seedDegree (G^k) := by
    have pu : seedDegree (G^k) = k*seedDegree G := P1_7_4_1.factorDegree_pow nz k 2
    rw [pu]
    exact Nat.mul_le_mul_left _ sv
  have pn := pow_ne_zero k nz
  by_cases fit : k*v ≤ s.U
  · have jb : k*a ≤ jetDegree (G^k) := by
      have pb : jetDegree (G^k) = k*jetDegree G := P1_7_4_1.factorDegree_pow nz k 0
      rw [pb]
      exact Nat.mul_le_mul_left _ ja
    have js : k*d ≤ (G^k).natDegree := by
      rw [Polynomial.natDegree_pow]
      exact Nat.mul_le_mul_left _ sd
    have rank := quotient_rank s (evaluated Crt w s W) (G^k) pn force
      (fun _ mem => evaluated_shape Crt w mem)
    unfold layerLoss K1_14.slots
    rw [ite_eq_left fit, ← jetSlots_eq]
    apply rank.trans
    apply Nat.mul_le_mul
    · apply card_le_card_of_injOn (fun z : ℕ × ℕ => (z.2, z.1))
      · intro z hz
        change z ∈ Koala6980.Solve09.positions s (G^k) at hz
        obtain ⟨_, j, l⟩ := mem_filter.mp hz
        change (z.2, z.1) ∈ Research6966.PadeRank.positions (s.B+1-k*a) (s.J+1-k*d)
        simp only [Research6966.PadeRank.positions, mem_filter, mem_product, mem_range]
        omega
      · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ same
        change (j,i) = (j',i') at same
        exact Prod.ext (congrArg Prod.snd same) (congrArg Prod.fst same)
    · unfold triangle
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul (by omega) (by omega)
  · have trivial : evaluated Crt w s W = ⊥ := by
      apply bot_unique
      intro R mem
      apply (Submodule.mem_bot FX).mpr
      by_contra rn
      have cap := ((rowCaps_iff R s).mp (evaluated_shape Crt w mem)).2.2
      obtain ⟨Q, eq⟩ := force R mem
      have qn : Q ≠ 0 := right_ne_zero_of_mul (eq ▸ rn)
      rw [eq, seedDegree_mul pn qn] at cap
      omega
    rw [trivial, finrank_bot]
    exact Nat.zero_le _

theorem no_forced_powers {h «Z» a d v : ℕ} {D : PoleData h}
    (Crt : CRTLift D) (w : I → L) (b : Bank) (ok : BankOK b) (hp : 0 < h)
    (fit : b.shape.J ≤ b.shape.B) (narrow : b.shape.J < 131071-h)
    (wide : b.shape.B*(131071-h) < «Z») (hd : 0 < d) (margin : Surplus b h «Z» a d v)
    {G : Jet} (nz : G ≠ 0) (ja : a ≤ jetDegree G) (sd : d ≤ G.natDegree)
    (sv : v ≤ seedDegree G) (physical : Research6966.HelperPhysicalModel.Model Crt G) :
    ¬ (∀ W < «Z», ∀ R ∈ evaluated Crt w b.shape W, G^((«Z»-1-W)/(2*h)+1) ∣ R) := by
  intro force
  obtain ⟨r,y,rfl,yu,margin⟩ := margin
  let q := thirdRequest b r a d v
  have pos : 0 < q.top h := (Nat.zero_le _).trans_lt wide
  apply Oct86.contradiction q y y le_rfl yu hp (by omega) Crt w physical nz sv ja sd
    (Nat.zero_le _) ok.moment.2 pos wide.le ok.nodes.le ok.moment.1 margin
  intro i W hw P mem
  unfold Research6966.HelperAvoidance.power
  rw [Nat.add_comm 1]
  exact force W hw _ (Submodule.subset_span ⟨P,mem.1,rfl⟩)

theorem common_power {h «Z» : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L)
    (s : Shape) (hp : 0 < h) (small : s.U < p) {G : Jet}
    (irr : Irreducible G) (slope : 0 < G.natDegree) (seeded : UsesSeed G)
    (common : ∀ Q ∈ evaluated Crt w s («Z»-1), G ∣ Q) :
    ∀ W < «Z», ∀ R ∈ evaluated Crt w s W, G^((«Z»-1-W)/(2*h)+1) ∣ R := by
  intro W hw R mem
  by_cases zero : R = 0
  · rw [zero]
    exact dvd_zero _
  exact forced hp hw irr seeded zero (evaluated_shape Crt w mem) small
    (fun i r bound => common _ (evaluated_mono Crt w rfl rfl rfl le_rfl bound
      (P0_10_1.evaluated_shift Crt w mem i r)))

theorem avoiding_row {h «Z» a d v : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L)
    (b : Bank) (ok : BankOK b) (hp : 0 < h) (fit : b.shape.J ≤ b.shape.B)
    (narrow : b.shape.J < 131071-h) (wide : b.shape.B*(131071-h) < «Z»)
    (small : b.shape.U < p) (hd : 0 < d) (margin : Surplus b h «Z» a d v)
    {G : Jet} (irr : Irreducible G) (seeded : UsesSeed G)
    (ja : a ≤ jetDegree G) (sd : d ≤ G.natDegree) (sv : v ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt w b.shape («Z»-1), ¬G ∣ Q := by
  by_contra! common
  obtain ⟨physical⟩ := Research6966.HelperPhysicalModel.exists_model Crt irr (hd.trans_le sd)
  exact no_forced_powers Crt w b ok hp fit narrow wide hd margin irr.ne_zero ja sd sv physical
    (common_power Crt w b.shape hp small irr (hd.trans_le sd) seeded common)

theorem Chart.avoiding_contact (c : Chart F) (b : Bank) (ok : BankOK b) {A r a d v : ℕ}
    (ha : A ≤ 179526) (hp : 0 < M.overhead.toNat) (fit : b.shape.J ≤ b.shape.B)
    (narrow : b.shape.J < 131071-M.overhead.toNat)
    (wide : Lower6960.HelperSource.WidthGuard b A M.overhead.toNat r)
    (small : b.shape.U < p) (hd : 0 < d)
    (margin : Surplus b M.overhead.toNat (cutoffCount b.shape A M.overhead.toNat r) a d v)
    {G : Jet} (irr : Irreducible G) (seeded : UsesSeed G)
    (ja : a ≤ jetDegree G) (sd : d ≤ G.natDegree) (sv : v ≤ seedDegree G) :
    ∃ Q ∈ evaluated c.crt (word M) b.shape (cutoffCount b.shape A M.overhead.toNat r-1),
      (¬G ∣ Q) ∧ K1_14_3.RowCaps Q b.shape ∧
        ∀ γ ∈ Γ, Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (r+1) Q := by
  obtain ⟨Q, mem, avoid⟩ := avoiding_row c.crt (word M) b ok hp fit narrow wide
    small hd margin irr seeded ja sd sv
  exact ⟨Q, mem, avoid, evaluated_shape c.crt (word M) mem,
    c.native ha mem (Lower6960.FreeSource.buffered_fit b A _ r wide)⟩

/-- The (2,2,1) test excludes two relatively prime common factors. -/
theorem no_two_common {h «Z» : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L)
    (b : Bank) (ok : BankOK b) (hp : 0 < h) (fit : b.shape.J ≤ b.shape.B)
    (narrow : b.shape.J < 131071-h) (wide : b.shape.B*(131071-h) < «Z»)
    (small : b.shape.U < p) (margin : Surplus b h «Z» 2 2 1)
    {G H : Jet} (cop : IsRelPrime G H)
    (g : Lower6960.PrefixRows.Common (evaluated Crt w b.shape («Z»-1)) G)
    (f : Lower6960.PrefixRows.Common (evaluated Crt w b.shape («Z»-1)) H) : False := by
  obtain ⟨ig, sg, ug, cg⟩ := g
  obtain ⟨ih, sh, uh, ch⟩ := f
  have nz := mul_ne_zero ig.ne_zero ih.ne_zero
  have sd : 2 ≤ (G*H).natDegree := by
    rw [Polynomial.natDegree_mul ig.ne_zero ih.ne_zero]
    omega
  have ja : 2 ≤ jetDegree (G*H) := by
    let P := G*H
    have top : (P.coeff P.natDegree).coeff P.leadingCoeff.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr nz)
    have hb := (K1_14_2_2_2_1.jetDegree_le P _).mp le_rfl _ _ top
    exact sd.trans ((Nat.le_add_left _ _).trans hb)
  have sv : 1 ≤ seedDegree (G*H) := by
    obtain ⟨j, i, pos⟩ := ug
    have h := (seedDegree_le G _).mp le_rfl j i
    rw [seedDegree_mul ig.ne_zero ih.ne_zero]
    omega
  obtain ⟨MG⟩ := Research6966.HelperPhysicalModel.exists_model Crt ig sg
  obtain ⟨MH⟩ := Research6966.HelperPhysicalModel.exists_model Crt ih sh
  apply no_forced_powers Crt w b ok hp fit narrow wide (by decide : 0 < 2) margin nz ja sd sv (MG.mul MH)
  intro W hw R mem
  exact Lower6960.HelperPrefix.product_power cop
    (common_power Crt w b.shape hp small ig sg ug cg W hw R mem)
    (common_power Crt w b.shape hp small ih sh uh ch W hw R mem)

section Owners
open Research6966
open Research6966.NativeGraphExceptional (den rhs)
open K1_14_3 (Surface Parent)
open K1_14_3 (SeedField)
open Lower6960.HelperSource (WidthGuard)

/-- An avoiding row from the triangular calculation controls both degrees
of the same witnessed product on the surviving parents. -/
theorem owner_caps {h A r a v : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L)
    (b : Bank) (ok : BankOK b) (hp : 0 < h) (fit : b.shape.J ≤ b.shape.B)
    (narrow : b.shape.J < 131071-h) (wide : WidthGuard b A h r)
    (small : b.shape.U < p) (char : r+1 < p) (pv : 0 < v)
    (margin : Surplus b h (cutoffCount b.shape A h r) a 1 v)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (ja : a ≤ G.graphDegree) (sv : v ≤ seedDegree N.poly)
    {parents : Finset Surface} {H : Equation} (witness : NativeWitnessBank.witnessed N parents H)
    {E : Shape} (paid : TerminalBanks.inside b.shape E)
    (geo : ∀ q ∈ parents, Parent q) (pass : ∀ q ∈ parents, TerminalBanks.Pass Crt w A E q) :
    (r+1)*H.natDegree ≤ b.shape.B + (G.graphDegree-1)*b.shape.J ∧
    (r+1)*K1_14_4.seedDegree H ≤ b.shape.U + b.shape.J*seedDegree N.poly := by
  have uses : UsesSeed N.poly := by
    by_contra no
    unfold UsesSeed at no
    push Not at no
    have zero := (seedDegree_le N.poly 0).mpr no
    omega
  obtain ⟨Q, mem, avoid⟩ := avoiding_row («Z» := cutoffCount b.shape A h r) Crt w b ok hp fit
    narrow wide small (by decide : 0 < 1) margin (NativeWitnessBank.irreducible N gp) uses
    (ja.trans_eq (HelperWeightCap.native_degree N gp).symm) (NativeGraphMarks.slope_degree N gp).ge sv
  have caps := (rowCaps_iff Q b.shape).mp (evaluated_shape Crt w mem)
  have cut := Lower6960.FreeSource.buffered_fit b A h r wide
  have div := witness.2 Q b.shape.J (r+1) caps.2.1 (fun q hq =>
    TerminalBanks.retained_order Crt w (geo q hq) (pass q hq) paid char cut mem)
  have qs := (seedDegree_le Q b.shape.U).mp caps.2.2
  have ns := (seedDegree_le N.poly _).mp le_rfl
  have hn := witness.1.primitive.ne_zero
  constructor
  · have joint (j : ℕ) (hj : j ∈ Q.support) : (Q.coeff j).natDegree+j ≤ b.shape.B := by
      have live : (Q.coeff j).coeff (Q.coeff j).natDegree ≠ 0 := by
        rw [Polynomial.coeff_natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hj)
      exact (evaluated_shape Crt w mem _ _ live).1
    exact (NativeProjectedWitness.avoiding_widths N gp hn Q (r+1) b.shape.J b.shape.B
      (fun _ => b.shape.U) (fun _ => seedDegree N.poly) avoid caps.2.1 joint
      (fun j i _ => (MvPolynomial.degreeOf_le_totalDegree ..).trans (qs j i))
      (fun j i _ => (MvPolynomial.degreeOf_le_totalDegree ..).trans (ns j i)) div).1
  · let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α := Equation)
    let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid Equation
    have eq := NativeProjectedWitness.graph_eq N gp
    have nz := TerminalProjection.integral_nonzero_of_avoids (den N) (rhs N) Q b.shape.J
      caps.2.1 (NativeGraphExceptional.den_ne N gp) (eq ▸ N.primitive) (eq ▸ avoid)
    have le := MvPolynomial.totalDegree_le_of_dvd_of_isDomain (map_dvd K1_14_4.seedView div)
      ((map_ne_zero_iff _ K1_14_4.seedView.injective).mpr nz)
    change K1_14_4.seedDegree (H^(r+1)) ≤
      K1_14_4.seedDegree (TerminalProjection.cleared (den N) (rhs N) Q b.shape.J) at le
    rw [K1_14_4.seedDegree_pow hn] at le
    exact le.trans (Koala6980.Solve09.cleared_bound (den N) (rhs N) Q
      b.shape.J b.shape.U (seedDegree N.poly) (ns 1)
      (fun i => by simpa [rhs, Polynomial.coeff_neg] using ns 0 i) caps.2.1 qs)

/-- Restricting the seed cap keeps all node and pole moments. -/
def withSeeds (b : Bank) (u : ℕ) : Bank :=
  ⟨⟨b.shape.m, b.shape.B, b.shape.J, u⟩, b.nodeRows, b.poleMoment⟩

theorem withSeeds_ok {b : Bank} (ok : BankOK b) (u : ℕ) : BankOK (withSeeds b u) :=
  ⟨ok.nodes, ok.moment⟩

private theorem computed_loss (s : Shape) (a v m : ℕ)
    (test : MiscMom.lp (fun i => layerLoss s a 1 v (i+1)) s.J = m) :
    avoidLoss s a 1 v = m := by
  rw [MiscMom.lp_eq (fun i => layerLoss s a 1 v (i+1)) (fun i => layerLoss s a 1 v (i+1))
    (fun _ => rfl),
    P1_7_1_3.evaluate_eq] at test
  exact test

/-- The four tail tests use the same shape as their terminal envelope
except for the total seed cap. -/
def TailTest (b : Bank) (h A U a v r e : ℕ) : Prop :=
  let t := withSeeds b U
  TerminalBanks.inside t.shape b.shape ∧ t.shape.J ≤ t.shape.B ∧ t.shape.J < 131071-h ∧
    WidthGuard t A h r ∧ t.shape.U < p ∧ r+1 < p ∧ 0 < v ∧
    Surplus t h (cutoffCount t.shape A h r) a 1 v ∧
    t.shape.B + (a-1)*t.shape.J < (r+1)*e

theorem TailTest.exclude {h A U a v r e : ℕ} {b : Bank} {D : PoleData h}
    {Crt : CRTLift D} {w : I → L} (test : TailTest b h A U a v r e)
    (ok : BankOK b) (hp : 0 < h)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (deg : G.graphDegree = a) {parents : Finset Surface} {H : Equation}
    (witness : NativeWitnessBank.witnessed N parents H) (many : e ≤ H.natDegree)
    (geo : ∀ q ∈ parents, Parent q)
    (pass : ∀ q ∈ parents, TerminalBanks.Pass Crt w A b.shape q) :
    seedDegree N.poly < v := by
  obtain ⟨paid, fit, narrow, wide, small, char, pv, margin, bound⟩ := test
  by_contra! high
  have lim := (owner_caps Crt w (withSeeds b U) (withSeeds_ok ok U) hp fit
    narrow wide small char pv margin N gp deg.ge high witness paid geo pass).1
  rw [deg] at lim
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left (r+1) many).trans lim)) bound

set_option maxHeartbeats 18000000 in
theorem middle_tail_1 {h : ℕ} (lo : 2600 ≤ h) (hi : h ≤ 3017) :
    TailTest middle h 179526 45000 1 160 116 27 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, ?_, ?_,
    by decide, by decide, by decide, ?_, by decide⟩
  · exact by change 644 < 131071-h; omega
  · exact by change 2921 * (131071-h) < 2103 * 179526 - 2*h*116; omega
  · exact Part29.certified (withSeeds middle 45000) 116 1 1 160 39375 [2716,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi

set_option maxHeartbeats 18000000 in
theorem middle_tail_2 {h : ℕ} (lo : 2600 ≤ h) (hi : h ≤ 3017) :
    TailTest middle h 179526 45000 2 161 127 30 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, ?_, ?_,
    by decide, by decide, by decide, ?_, by decide⟩
  · exact by change 644 < 131071-h; omega
  · exact by change 2921 * (131071-h) < 2103 * 179526 - 2*h*127; omega
  · exact Part29.certified (withSeeds middle 45000) 127 2 1 161 38250 [2628,2719,3005,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi

set_option maxHeartbeats 18000000 in
theorem middle_tail_3 {h : ℕ} (lo : 2600 ≤ h) (hi : h ≤ 3017) :
    TailTest middle h 179526 45000 3 176 135 33 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, ?_, ?_,
    by decide, by decide, by decide, ?_, by decide⟩
  · exact by change 644 < 131071-h; omega
  · exact by change 2921 * (131071-h) < 2103 * 179526 - 2*h*135; omega
  · exact Part29.certified (withSeeds middle 45000) 135 3 1 176 38250 [2626,2711,2978,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi

set_option maxHeartbeats 18000000 in
theorem middle_tail_4 {h : ℕ} (lo : 2600 ≤ h) (hi : h ≤ 3017) :
    TailTest middle h 179526 45000 4 211 147 35 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, ?_, ?_,
    by decide, by decide, by decide, ?_, by decide⟩
  · exact by change 644 < 131071-h; omega
  · exact by change 2921 * (131071-h) < 2103 * 179526 - 2*h*147; omega
  · exact Part29.certified (withSeeds middle 45000) 147 4 1 211 37125 [2626,2711,2978,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi

end Owners
end FirstOrder
section Helpers
open P1_7 (Bank debit)
open P3_7_1 (BankOK)
open Lower6960.PrefixRows (Common)
open Lower6960.HelperSource (WidthGuard)

/-- Reduce the exceptional common prime to the seven seed tests of §10. -/
theorem helper_bounds {h «Z» : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L)
    (b : Bank) (ok : BankOK b) (hp : 0 < h) (fit : b.shape.J ≤ b.shape.B)
    (narrow : b.shape.J < 131071-h) (wide : b.shape.B*(131071-h) < «Z»)
    (small : b.shape.U < p) (limit : ℕ → ℕ)
    (two : Surplus b h «Z» 2 2 1) (eight : Surplus b h «Z» 8 1 1)
    (tests : ∀ a, 1 ≤ a → a ≤ 7 → Surplus b h «Z» a 1 (limit a + 1))
    {G : Jet} (g : Common (evaluated Crt w b.shape («Z»-1)) G) :
    G.natDegree = 1 ∧ 1 ≤ jetDegree G ∧ jetDegree G ≤ 7 ∧
      1 ≤ seedDegree G ∧ seedDegree G ≤ limit (jetDegree G) := by
  obtain ⟨irr, slope, seeded, shared⟩ := g
  have impossible {a d v : ℕ} (hd : 0 < d) (margin : Surplus b h «Z» a d v)
      (ja : a ≤ jetDegree G) (sd : d ≤ G.natDegree) (sv : v ≤ seedDegree G) : False := by
    obtain ⟨Q, mem, avoid⟩ := avoiding_row Crt w b ok hp fit narrow wide small hd
      margin irr seeded ja sd sv
    exact avoid (shared Q mem)
  have low : G.natDegree ≤ jetDegree G := by
    have live : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr irr.ne_zero)
    have bound := (K1_14_2_2_2_1.jetDegree_le G _).mp le_rfl _ _ live
    omega
  have sv : 1 ≤ seedDegree G := by
    obtain ⟨j, i, pos⟩ := seeded
    exact pos.trans_le ((seedDegree_le G _).mp le_rfl j i)
  have one : G.natDegree = 1 := by
    by_contra ne
    exact impossible (by decide : 0 < 2) two (by omega) (by omega) sv
  have maxjet : jetDegree G ≤ 7 := by
    by_contra! big
    exact impossible (by decide : 0 < 1) eight big slope sv
  have minjet : 1 ≤ jetDegree G := by omega
  refine ⟨one, minjet, maxjet, sv, ?_⟩
  by_contra! big
  exact impossible (by decide : 0 < 1) (tests _ minjet maxjet) le_rfl slope big

end Helpers

#print axioms chart_exists
#print axioms Chart.free_row
#print axioms Chart.avoiding_contact
#print axioms no_two_common
#print axioms helper_bounds
#print axioms owner_caps
#print axioms middle_tail_1
#print axioms middle_tail_2
#print axioms middle_tail_3
#print axioms middle_tail_4
end
end Koala6980.Part29
