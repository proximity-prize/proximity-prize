import ProximityPrize.SubmissionLower.BookFullColumns7054
import ProximityPrize.SubmissionLower.BookFullCapacity7054
import ProximityPrize.SubmissionLower.BookFullSingle7054
import ProximityPrize.SubmissionLower.BookFullHighSeed7054
import ProximityPrize.SubmissionLower.BookRectClearOpen7054
import ProximityPrize.SubmissionLower.BookRectHyperplane7054

set_option autoImplicit false
set_option Elab.async false

section FullClipped7054

set_option maxHeartbeats 570000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}

lemma sqPlus_eq {x : ℤ} (h : 0 ≤ x) : sqPlus x = x * (x+1) := by
  simp only [sqPlus,Int.toNat_of_nonneg h]

lemma sqPlus_zero {x : ℤ} (h : x ≤ 0) : sqPlus x = 0 := by
  simp [sqPlus,show x.toNat = 0 by omega]

lemma row_sum {i S : ℕ} (hi : i ≤ radius w a) (ha : a ≤ w) (hw : w ≤ D)
    (hs : 2*w ≤ S) :
    2 * (∑ q ∈ Ico a (D+1), rowRank S w q a i) =
      (rowTop S w a i-a)*(rowTop S w a i-a+1) -
      sqPlus (rowTop S w a i-D-1) -
      (rowLow w a i-a)*(rowLow w a i-a+1) := by
  have h : a ≤ D+1 := by omega
  unfold rowRank
  rw [Finset.sum_sub_distrib,mul_sub,sqPlus_sum _ h,sqPlus_sum _ h]
  unfold rowLow rowTop radius
  unfold radius at hi
  rw [sqPlus_eq (x:=(S:ℤ)+w-2*a+min a (w-a)-2*i-a) (by omega),
      sqPlus_eq (x:=(w:ℤ)-min a (w-a)+i-a) (by omega),
      sqPlus_zero (x:=(w:ℤ)-min a (w-a)+i-D-1) (by omega),sub_zero]

lemma clip_sum (x : ℤ) (m : ℕ) :
    6 * (∑ i ∈ range m, sqPlus (x-2*i)) =
      quadratic x (-2) (min m ((x+1).toNat/2)) := by
  let n := min m ((x+1).toNat/2)
  have h : range n ⊆ range m := range_mono (min_le_left _ _)
  have he : ∑ i ∈ range n, sqPlus (x-2*i) = ∑ i ∈ range m, sqPlus (x-2*i) := by
    apply Finset.sum_subset h
    intro i hi hi'
    simp only [mem_range,n] at hi hi'
    exact sqPlus_zero (by omega)
  rw [←he,←quadratic_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [n,mem_range] at hi
  rw [sqPlus_eq (by omega)]
  ring

end
end Koala7054.Columns

end FullClipped7054

section FullRankFormula7054

set_option maxHeartbeats 700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}

/-- Twelve times the ordinary rank attributed to a single column. -/
def columnRank (S D w a : ℕ) : ℤ :=
  let r := radius w a
  let x : ℤ := (S:ℤ)+w-3*a+r
  let y : ℤ := (S:ℤ)+w-D-2*a+r-1
  let z : ℤ := (w:ℤ)-a-r
  quadratic x (-2) (r+1) - quadratic y (-2) (min (r+1) ((y+1).toNat/2)) -
    quadratic z 1 (r+1)

lemma rank_column {S : ℕ} (ha : a ≤ w) (hw : w ≤ D) (hs : 2*w ≤ S) :
    12 * (∑ i ∈ range (radius w a+1), ∑ q ∈ Ico a (D+1), rowRank S w q a i) =
      columnRank S D w a := by
  let r := radius w a
  let x : ℤ := (S:ℤ)+w-3*a+r
  let y : ℤ := (S:ℤ)+w-D-2*a+r-1
  let z : ℤ := (w:ℤ)-a-r
  have h (i : ℕ) (hi : i ∈ range (r+1)) :
      2 * (∑ q ∈ Ico a (D+1), rowRank S w q a i) =
        (x + -2*i)*(x + -2*i+1) - sqPlus (y-2*i) - (z+1*i)*(z+1*i+1) := by
    have ht : rowTop S w a i-a = x + -2*i := by unfold rowTop x r;ring
    have hp : rowTop S w a i-D-1 = y-2*i := by unfold rowTop y r;ring
    have hb : rowLow w a i-a = z+1*i := by unfold rowLow z r;ring
    rw [row_sum (Nat.le_of_lt_succ (mem_range.mp hi)) ha hw hs,ht,hp,hb]
  rw [show (12:ℤ) = 6*2 by decide,mul_assoc,Finset.mul_sum,Finset.sum_congr rfl h,
      Finset.sum_sub_distrib,Finset.sum_sub_distrib,mul_sub,mul_sub,quadratic_sum,clip_sum,
      quadratic_sum]
  rfl

lemma rank_formula {S : ℕ} (hw : w ≤ D) (hs : 2*w ≤ S) :
    12 * (triRank S D w w (w/2):ℤ) =
      ∑ a ∈ range (w+1), columnRank S D w a := by
  rw [rank_columns hs,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => rank_column (Nat.le_of_lt_succ (mem_range.mp ha)) hw hs

end
end Koala7054.Columns

end FullRankFormula7054

section FullTabulate7054

set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}

/-- Accumulate the columns using primitive recursion, avoiding the construction
of any finite sets when evaluating parameter certificates. -/
def tally (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => tally f n + f n

lemma tally_eq (f : ℕ → ℤ) (n : ℕ) :
    tally f n = ∑ a ∈ range n, f a := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,sum_range_succ]

structure Table where
  count : ℤ
  degree : ℤ
  income : ℤ
  loss : ℤ
deriving DecidableEq

def table (D w : ℕ) : Table :=
  let n := w+1
  { count := tally (fun a => atoms D w a) n
    degree := tally (fun a => (atoms D w a:ℤ)*(D+a)) n
    income := tally (fun a => (atoms D w a:ℤ)*(2*a+radius w a)) n
    loss := tally (spread D w) n }

/-- Record ordinary rank separately to allow reusing the shape. -/
def nodeFee (D w S : ℕ) := tally (columnRank S D w) (w+1)

lemma table_count (D w : ℕ) :
    (table D w).count = (triCount D w w (w/2):ℤ) := by
  simp [table,support_count,tally_eq]

lemma table_degree (hw : w ≤ D) :
    (table D w).degree = 2 * (triDegreeSum D w w (w/2):ℤ) := by
  simp only [table,tally_eq,support_degree hw]

lemma table_income (D w : ℕ) :
    (table D w).income = 2 * (triIndexSum D w w (w/2):ℤ) := by
  simp only [table,tally_eq,support_index]

lemma table_loss (hw : w ≤ D) :
    24 * (pluckerG D w w (w/2) (D+w) 0:ℤ) ≤ (table D w).loss := by
  simp only [table,tally_eq]
  exact price_bound hw

lemma table_rank {S : ℕ} (hw : w ≤ D) (hs : 2*w ≤ S) :
    nodeFee D w S = 12 * (triRank S D w w (w/2):ℤ) := by
  simp only [nodeFee,tally_eq,rank_formula hw hs]


end
end Koala7054.Columns

end FullTabulate7054

section FullBalance7054

set_option maxHeartbeats 1120000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}

def net (C : Table) (F : ℤ) (N S T v : ℕ) (k : ℤ) : ℤ :=
  24*((S:ℤ)*T-v)*C.count - 12*k*C.degree + 12*C.income - 2*N*F

def balance (C : Table) (F : ℤ) (N S T v k h A B : ℕ) : ℤ :=
  ((A:ℤ)+1)*(B+1)*net C F N S T v (k-2*(h:ℤ)) - (A+B+2:ℤ)*h*C.loss

lemma positive {S : ℕ} (hw : w ≤ D) (hs : 2*w ≤ S) {N T v h A B : ℕ}
    (hp : 0 < balance (table D w) (nodeFee D w S) N S T v k h A B) :
    0 < ((A + 1 : ℤ) * (B + 1 : ℤ) *
        (((S : ℤ) * T - (v:ℤ)) * triCount D w w (w/2) - (k : ℤ) * triDegreeSum D w w (w/2) +
        triIndexSum D w w (w/2) - (N : ℤ) * triRank S D w w (w/2)) +
      (B + 1 : ℤ) * (h : ℤ) * ((A + 1 : ℤ) * pluckerU D w w (w/2) (D + w) 0 - pluckerG D w w (w/2) (D + w) 0) +
      (A + 1 : ℤ) * (h : ℤ) * ((B + 1 : ℤ) * pluckerU D w w (w/2) (D + w) 0 - pluckerG D w w (w/2) (D + w) 0)) := by
  unfold balance net at hp
  rw [table_count,table_degree hw,table_income,table_rank hw hs] at hp
  rw [units D w]
  have hl := mul_le_mul_of_nonneg_left (table_loss hw)
    (by positivity : 0 ≤ (A+B+2:ℤ)*h)
  linarith only [hp,hl]


end
end Koala7054.Columns

end FullBalance7054

section FullEngine7054

set_option maxHeartbeats 1510000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


def Budget (h S T k D w t u g f A B v : ℕ) : Prop :=
  0 < ((A + 1 : ℤ) * (B + 1 : ℤ) *
        (((S : ℤ) * T - (v:ℤ)) * triCount D w t u - (k : ℤ) * triDegreeSum D w t u +
        triIndexSum D w t u - (Fintype.card I : ℤ) * triRank S D w t u) +
      (B + 1 : ℤ) * (h : ℤ) * ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) +
      (A + 1 : ℤ) * (h : ℤ) * ((B + 1 : ℤ) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f))

def Window (S : System) (g f : ℕ) : Prop :=
  ∃ Q : Poly5, Q ≠ 0 ∧ Q ∈ S ∧
    ∀ i ≤ g, ∀ j ≤ f, ∃ r ∈ S, pack BaseField r = mix i j (pack BaseField Q)

theorem has_window {u del} (M : P1.ModelAt 35523 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178846 M Γ) (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 3809)
    {D w S A B g f : ℕ}
    (hm : 47777+M.overhead.toNat ≤ 3*M.overhead.toNat*e)
    (hv : 3*M.overhead.toNat*m < S*178846+2*M.overhead.toNat*(D+w))
    (hp : Budget M.overhead.toNat S 178846 (b7000+M.overhead.toNat) D w w (w/2)
      g f A B (3*M.overhead.toNat*m)) :
    Window (dense M F Γ (cap4OfRow D w w (w/2), A) B e 1 m) g f := by
  set h := M.overhead.toNat
  have hhlo : 0 < h := by omega
  have hhhi : h < K1.p := by change h < 2130706433;omega
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  have hdeg_mark : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ b7000 + h := by
    intro γ hγ
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits_mark : ∀ γ (hγ : γ ∈ Γ), ∀ j ∈ (F.mark γ hγ).bad.support,
      (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro γ hγ j hj
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]

  obtain ⟨P,hpne,hamb,hphys,h0,h1⟩ := two_donor hhlo hhhi Dpole Crt wordL S 178846
    (b7000+h) D w w (w/2) g f A B (3*h*m) hp
  have hall (a : ℕ) (ha : a ≤ g) (b : ℕ) (hb : b ≤ f) :
      sourceToPoly5 (mixed a b P) ∈ dense M F Γ (cap4OfRow D w w (w/2), A) B e 1 m := by
    obtain ⟨hdeg,hcap⟩ := sourceToPoly5_caps
      (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (mixed_amb hamb a b))
    apply dense_of_order ⟨hdeg,hcap⟩
    intro γ hγ i j d hd
    have hk : b7000 = 131071 := rfl
    apply two_order (τ:=3*h*e) (v:=3*h*m) hamb (by omega) (by omega) hphys
      (hdeg_mark γ hγ) (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement
      (hhits_mark γ hγ) (hres γ hγ) hnode h0 h1 ha hb
    · omega
    · exact le_of_eq (Nat.sub_add_cancel hv.le)
    · rw [one_mul] at hd
      rw [mul_assoc,←mul_add]
      exact Nat.mul_le_mul_left _ hd
  refine ⟨_,sourceToPoly5_ne_zero hpne,hall 0 (Nat.zero_le _) 0 (Nat.zero_le _),?_⟩
  intro a ha b hb
  exact ⟨_,hall a ha b hb,entry_steps P a b⟩

theorem has_dense {u del} (M : P1.ModelAt 35523 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178846 M Γ) (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 3809)
    {D w S A B : ℕ} (hw : w ≤ D) (hs : 2*w ≤ S)
    (hm : 47777+M.overhead.toNat ≤ 3*M.overhead.toNat*e)
    (hv : 3*M.overhead.toNat*m < S*178846+2*M.overhead.toNat*(D+w))
    (hp : 0 < balance (table D w) (nodeFee D w S) 262144 S 178846 (3*M.overhead.toNat*m)
      (b7000+M.overhead.toNat) M.overhead.toNat A B) :
    ∃ f : Poly5, f ≠ 0 ∧ f ∈ dense M F Γ (cap4OfRow D w w (w/2), A) B e 1 m := by
  have hp' := positive hw hs hp
  rw [show 262144 = Fintype.card I from ProximityPrize.Benchmark.IRSProfile.card_index.symm] at hp'
  obtain ⟨Q,hn,hQ,_⟩ := has_window (D:=D) (w:=w) (S:=S) (A:=A) (B:=B) (g:=0) (f:=0)
    M F hlo hhi hm hv hp'
  exact ⟨Q,hn,hQ⟩


end
end Koala7054.Contact

end FullEngine7054

section FullEndpoint7054

set_option maxHeartbeats 650000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}

def gain (C : Table) (F : ℤ) (S A B m h : ℕ) : ℤ :=
  balance C F 262144 S 178846 (3*h*m) (131071+h) h A B

lemma gain_min {C : Table} {F : ℤ} {S A B m lo hi h : ℕ}
    (hl : lo ≤ h) (hr : h ≤ hi)
    (hlo : 0 < gain C F S A B m lo) (hhi : 0 < gain C F S A B m hi) :
    0 < gain C F S A B m h := by
  let slope : ℤ := ((A:ℤ)+1)*(B+1)*(12*C.degree-72*m*C.count) -
                     (A+B+2:ℤ)*C.loss
  have diff (i j : ℕ) : gain C F S A B m i - gain C F S A B m j = (i-j:ℤ)*slope := by
    unfold gain balance net slope
    push_cast
    ring
  rcases le_total 0 slope with hx|hx
  · refine hlo.trans_le ?_
    rw [←sub_nonneg,diff]
    exact mul_nonneg (by omega) hx
  · refine hhi.trans_le ?_
    rw [←sub_nonneg,diff]
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) hx

structure Data where
  D : ℕ
  w : ℕ
  S : ℕ
  A : ℕ
  B : ℕ
  e : ℕ
  m : ℕ

def Valid (p : Data) (C : Table) (F : ℤ) (lo hi : ℕ) : Prop :=
  p.w ≤ p.D ∧ 2*p.w ≤ p.S ∧
  0 < p.e ∧ 47777+lo ≤ 3*lo*p.e ∧ 3*hi*p.m < p.S*178846 ∧
  0 < gain C F p.S p.A p.B p.m lo ∧ 0 < gain C F p.S p.A p.B p.m hi

instance (p : Data) (C : Table) (F : ℤ) (lo hi : ℕ) :
    Decidable (Valid p C F lo hi) := by unfold Valid;infer_instance


end
end Koala7054.Columns

end FullEndpoint7054

section FullSupply7054

set_option maxHeartbeats 940000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns

def Ready (d : Data) (lo hi : ℕ) : Prop :=
  Valid d (table d.D d.w) (nodeFee d.D d.w d.S) lo hi

lemma ready_of {d : Data} {C : Table} {fee : ℤ} {lo hi : ℕ}
    (hc : table d.D d.w = C) (hf : nodeFee d.D d.w d.S = fee) (h : Valid d C fee lo hi) :
    Ready d lo hi := by rwa [Ready,hc,hf]

lemma Ready.start {d : Data} {lo hi : ℕ}
    (hv : Ready d lo hi)
    {u del} (M : P1.ModelAt 35523 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178846 M Γ) (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 3809)
    (hl : lo ≤ M.overhead.toNat) (hr : M.overhead.toNat ≤ hi) :
    ¬baseOf (dense M F Γ (cap4OfRow d.D d.w d.w (d.w/2), d.A) d.B d.e 1 d.m) ⊥ := by
  obtain ⟨hw,hs,he,hm,hpos,hp,hq⟩ := hv
  have hc : 47777+M.overhead.toNat ≤ 3*M.overhead.toNat*d.e := by
    nlinarith only [he,hm,hl]
  have ht : 3*M.overhead.toNat*d.m < d.S*178846+2*M.overhead.toNat*(d.D+d.w) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr))
      (lt_of_lt_of_le hpos (Nat.le_add_right _ _))
  obtain ⟨f,hn,hf⟩ := has_dense M F hlo hhi hw hs hc ht (gain_min hl hr hp hq)
  exact fun h => hn (Ideal.mem_bot.mp (h f hf))


end
end Koala7054.Contact

end FullSupply7054

section RectTuned7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat
namespace Rect
namespace Ladder
local instance denseRingTuned : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}


open Contact
variable {d₀ w g a₀ b₀ i₀ j₀ : ℕ}

abbrev cutBox (d₀ w a₀ : ℕ) : Class4 := ((d₀,w,w/2,w),a₀)

structure Tuned (U : System) (d₀ w a₀ b₀ g l : ℕ) : Prop where
  size : ∀ f ∈ U, Size f (cutBox d₀ w a₀) b₀
  sample : Window U g l

variable {U : System}

theorem Tuned.obtain (h : Tuned U d₀ w a₀ b₀ g l) (hh : baseOf U W) :
    ∃ f : Poly5, f ≠ 0 ∧ Size f (cutBox d₀ w a₀) b₀ ∧
      FullRect (liftIdeal W) (pack BaseField f) g l := by
  obtain ⟨f,hn,hf,he⟩ := h.sample
  refine ⟨f,hn,h.size f hf,?_⟩
  intro i hi j hj
  obtain ⟨r,hr,hrf⟩ := he i hi j hj
  rw [← hrf]
  exact mem_pack.mpr (hh r hr)

theorem Tuned.clear (h : Tuned U d₀ w a₀ b₀ g l)
    (hn : d₀+a₀+b₀ < p7000) (hw : w ≤ g+l) (hg : w/2 ≤ g) (hl : w/2 ≤ l)
    (hh : ClearAxes (liftIdeal W) x y) (hf : OpenThree (liftIdeal W)) :
    ¬baseOf U W := by
  intro hv
  obtain ⟨f,hf0,hsize,hr⟩ := h.obtain hv
  exact hh.escape hf ((box_total hsize).trans_lt hn)
    ((pack BaseField).injective.ne (by simpa using hf0)) (box_band hsize hg hl) hw hr

theorem tuned_of {q₀ : ℕ} (ha : Window (dense M F A (cap4OfRow d₀ w w (w/2), a₀) b₀ e q₀ m) g l) :
    Tuned (dense M F A (cutBox d₀ w a₀) b₀ e q₀ m) d₀ w a₀ b₀ g l := by
  rw [cap4OfRow,min_eq_left (Nat.le_add_right _ _)] at ha
  exact ⟨fun _ hh => hh.1,ha⟩


end Ladder
end Rect

end
end Koala7054

end RectTuned7054

section RectTwinSeeds7054

set_option maxHeartbeats 660000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat
namespace Rect
namespace Ladder
local instance denseRingTwinSeeds : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}


open Contact
variable {d₀ w g a₀ b₀ i₀ j₀ : ℕ}

variable {U : System}

def TwinTuned (U : System) (d₀ w a₀ b₀ g : ℕ) : Prop :=
  Tuned U d₀ w a₀ b₀ g 0 ∧ Tuned U d₀ w a₀ b₀ 0 g

lemma TwinTuned.divide (h : TwinTuned U d₀ w a₀ b₀ g) (hp : W.IsPrime)
    (hh : baseOf U W) (ha : awake (liftIdeal W)) (hg : g < p7000)
    (hx : liftIdeal W = Ideal.span {x}) :
    ∃ f : Poly5, f ≠ 0 ∧ f ∈ U ∧ x^(g+1) ∣ pack BaseField f := by
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  rcases ha with ha|ha
  · obtain ⟨f,hn,hf,hw⟩ := h.1.sample
    refine ⟨f,hn,hf,hyper_pow hP hx ha hg ?_⟩
    intro i hi
    obtain ⟨r,hr,he⟩ := hw i (by omega) 0 le_rfl
    exact (show mix i 0 (pack BaseField f) ∈ liftIdeal W by rw [←he];exact mem_pack.mpr (hh r hr))
  · obtain ⟨f,hn,hf,hw⟩ := h.2.sample
    refine ⟨f,hn,hf,hyper_pow hP hx ha hg ?_⟩
    intro i hi
    obtain ⟨r,hr,he⟩ := hw 0 le_rfl i (by omega)
    exact (show mix 0 i (pack BaseField f) ∈ liftIdeal W by rw [←he];exact mem_pack.mpr (hh r hr))

lemma powCap (h : x^(g+1) ∣ y) (hn : y ≠ 0) (t : Fin 5) :
    (g+1)*x.degreeOf t ≤ y.degreeOf t := by
  obtain ⟨z,rfl⟩ := h
  have hx : x ≠ 0 := by intro he; apply hn; rw [he,zero_pow (Nat.succ_ne_zero _),zero_mul]
  have hz : z ≠ 0 := right_ne_zero_of_mul hn
  rw [degreeOf_mul_eq (pow_ne_zero _ hx) hz,degreeOf_pow_eq _ _ _ hx]
  omega

lemma TwinTuned.tight (h : TwinTuned U d₀ w a₀ b₀ g) (hp : W.IsPrime)
    (hh : baseOf U W) (ha : awake (liftIdeal W)) (hg : g < p7000)
    (hx : liftIdeal W = Ideal.span {x}) (hw : w/2 ≤ g) :
    x.degreeOf 2 = 0 ∧ x.degreeOf 1 ≤ 1 ∧
      (g+1)*x.degreeOf 0 ≤ d₀ ∧ (g+1)*x.degreeOf 3 ≤ a₀ ∧ (g+1)*x.degreeOf 4 ≤ b₀ := by
  obtain ⟨f,hn,hf,hdiv⟩ := h.divide hp hh ha hg hx
  have hb := powCap hdiv ((pack BaseField).injective.ne (by simpa using hn))
  have hc (t : Fin 5) (r : ℕ) (h : ∀ m ∈ (pack BaseField f).support, m t ≤ r) :
      (g+1)*x.degreeOf t ≤ r :=
    (hb t).trans (by rw [degreeOf_eq_sup];exact Finset.sup_le h)
  have hs := h.1.size _ hf
  have h₂ := hc 2 (w/2) (fun _ hm => (box5 hs hm).2.1)
  have h₁ := hc 1 w (fun _ hm => (Nat.le_add_right _ _).trans (box5 hs hm).2.2.1)
  refine ⟨?_,?_,hc 0 _ ?_,hc 3 _ (fun _ hm => (box5 hs hm).2.2.2.1),
    hc 4 _ (fun _ hm => (box5 hs hm).2.2.2.2)⟩
  · by_contra! hn
    have := Nat.le_mul_of_pos_right (g+1) (Nat.pos_of_ne_zero hn)
    omega
  · by_contra! hn
    have := Nat.mul_le_mul_left (g+1) hn
    omega
  · intro m hm
    have := (box5 hs hm).1
    omega


end Ladder
end Rect

end
end Koala7054

end RectTwinSeeds7054
