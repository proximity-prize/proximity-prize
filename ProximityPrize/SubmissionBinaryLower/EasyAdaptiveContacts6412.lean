import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthClearing6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthRows6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalFourth6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalSums6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option Elab.async false
set_option maxRecDepth 5800
attribute [local irreducible] Ndom

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
local notation "ι" => algebraMap L[X] EL

private theorem lz (f : L[X]) (h : f≠0) : ι f≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] EL)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem adaptive_clear_contact (x : L) (w q errA errB clear : EL)
    (cN : clear≠0) (aN : errA≠0) (bN : errB≠0)
    (wReg : 0≤ord x w) (qReg : 0≤ord x q)
    (eq : w+q^4=clear^4*(errA+errB)) :
    let contact := 4*ord x clear+min (ord x errA) (ord x errB)
    w-q^4=0 ∨ ((4*(contact.toNat/4):ℕ):ℤ)≤ord x (w-q^4) := by
  let t := 4*ord x clear+min (ord x errA) (ord x errB)
  have id : w-q^4=w+q^4 := by rw [sub_eq_add_neg,CharTwo.neg_eq]
  by_cases h : w-q^4=0
  · exact Or.inl h
  have nn : errA+errB≠0 := fun z => h (by rw [id,eq,z,mul_zero])
  have lo := min_le_ord_add x aN bN nn
  have e : ord x (w-q^4)=4*ord x clear+ord x (errA+errB) := by
    rw [id,eq,ord_mul x (pow_ne_zero 4 cN) nn,ord_pow x cN] <;> rfl
  have m : t≤ord x (w-q^4) := by unfold t; linarith only [lo,e]
  have n : 0≤ord x (w-q^4) := by
    have qq : q^4=0 ∨ 0≤ord x (q^4) := by
      by_cases n : q=0
      · exact Or.inl (by rw [n,zero_pow (by decide)])
      · right
        rw [ord_pow x n]
        positivity
    have hn : w+q^4≠0 := fun z => h (id.trans z)
    have h := general_ord_add_lower x hn (Or.inr wReg) qq
    rw [min_self,←id] at h
    exact h
  have b := Nat.div_mul_le_self t.toNat 4
  have c : ((4*(t.toNat/4):ℕ):ℤ)≤((t.toNat:ℕ):ℤ) := by exact_mod_cast (by simpa only [mul_comm] using b)
  have d : (t.toNat:ℤ)≤ord x (w-q^4) := by omega
  exact Or.inr (c.trans d)

noncomputable def adaptiveFourthNumber (total contact : ℤ) : ℕ :=
  if total≤contact then contact.toNat/4 else total.toNat/4

theorem adaptive_contact_dominates6412 (total contact : ℤ) (active : Bool) :
    (if active then contact.toNat/4 else 0) ≤ adaptiveFourthNumber total contact := by
  unfold adaptiveFourthNumber
  split_ifs <;> omega

theorem native_adaptive_fourth6412 (data : A.TerminalData B r)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : 4≤j) (e : K[X]) (en : B.den=e^(2^j)) (sites : Finset L)
    (budget : spatialDegree (terminalFourthCleared data) ≤
      ((∑ z∈sites,4*adaptiveFourthNumber (ord z (terminalFourthCleared data))
          (terminalContactOrder data z):ℕ):ℤ)) :
    ∃ C₄ : EL,C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B) := by
  classical
  let w := terminalFourthCleared data
  let approx := terminalFourthApprox A B j e
  let clear := terminalFourthDenominator A B
  let active := fun z => ord z w ≤ terminalContactOrder data z
  let block := fun z => adaptiveFourthNumber (ord z w) (terminalContactOrder data z)
  have eN : e≠0 := fun eq => B.den_ne (by rw [en,eq,zero_pow (by positivity)])
  have wr := terminalFourthCleared_regular data p0 bn qn p2 q2 r2 Tn norm cap primitive
  have qr := terminalFourthApprox_regular data bn j e eN
  have relation := terminalFourthCleared_relation data j ((by decide : 2≤4).trans level) e en
  have cn : clear≠0 := terminalFourthDenominator_ne
  have cin : ι clear≠0 := lz _ cn
  have lift (t : E) (non : t≠0) : ext t≠0 := (_root_.map_ne_zero ext).mpr non
  have agree (z : L) (_ : z∈sites) :
      let a := if active z then approx else 0
      w-a^4=0 ∨ ((4*block z:ℕ):ℤ)≤ord z (w-a^4) := by
    by_cases yes : active z
    · dsimp only
      rw [if_pos yes]
      have h := adaptive_clear_contact z w approx (ext data.fourthErrA) (ext data.fourthErrB)
        (ι clear) cin (lift _ data.fourthErrA_ne) (lift _ data.fourthErrB_ne)
        (wr z) (qr z) relation
      have hc := terminalFourthDenominator_ord (A:=A) (B:=B) z
      change ord z (ι clear)=_ at hc
      rw [hc] at h
      change w-approx^4=0 ∨ ((4*adaptiveFourthNumber (ord z w) (terminalContactOrder data z):ℕ):ℤ)≤_
      rw [adaptiveFourthNumber,if_pos yes]
      simpa only [terminalContactOrder,←mul_add] using h
    · dsimp only
      rw [if_neg yes,zero_pow (by decide : (4:ℕ)≠0),sub_zero]
      right
      change ((4*(adaptiveFourthNumber (ord z w) (terminalContactOrder data z)):ℕ):ℤ)≤ord z w
      rw [adaptiveFourthNumber,if_neg yes]
      have h : 0≤ord z w := wr z
      omega
  obtain ⟨C₄,power⟩ := terminal_fourth_of_clearing (F:=L)
    (ext (A.terminalV B)*ext data.S*ext (A.terminalY B)) w approx clear cn rfl
    wr qr sites active block agree budget
  exact ⟨C₄,power.symm⟩

#print axioms native_adaptive_fourth6412
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
