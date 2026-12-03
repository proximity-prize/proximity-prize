import ProximityPrize.SubmissionLower.CP_EarlyJoinRescueBase
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.Z6969Pack0561
set_option Elab.async false

-- merge9 module CP_EarlyJoinBridgeMainBase
section Merged_CP_EarlyJoinBridgeMainBase

section Z6969Source0583
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

namespace Lower6960.EarlyJoinBridgeKnownHelper
noncomputable section

open Finset Polynomial
open K1_14 (Jet Seeds Equation FX L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open PrefixRows (Common Prepared power_caps)
open Checkpoint.MidJoinStockWindow
open Research6966
open DifferentialContact (Native native_power native_strip)
open scoped Classical

def restricted (q : Request) {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : K1.I → L) :
    Submodule FX Jet :=
  evaluated Crt w q.shape (top q h - 1)

theorem common_of_le {V W : Submodule FX Jet} {G : Jet} (sub : V ≤ W) (known : Common W G) :
    Common V G :=
  ⟨known.1, known.2.1, known.2.2.1, fun Q₁ hX => known.2.2.2 Q₁ (sub hX)⟩

/-- A positive conditioned physical certificate contains a nonzero actual source row. -/
theorem restricted_nonzero (q : Request) {h lo hi : ℕ} (hh : 0 < h) (hmax : h ≤ 131070)
    (hlo : lo ≤ h) (hhi : h ≤ hi) (narrow : q.shape.J < 131071 - hi)
    (slope : 0 < q.slope) (certificate : Triangular q lo hi) (rank : P3_7_1.BankOK q.bank)
    (wide : HelperSource.WidthGuard q.bank 179720 h q.reserve)
    {D : PoleData h} (Crt : CRTLift D) (w : K1.I → L) :
    ∃ P ∈ restricted q Crt w, P ≠ 0 := by
  have gain := triangle_positive q hh hlo hhi narrow slope certificate
  apply FreeSource.nonzero_row Crt w q.bank 179720 q.reserve hh hmax rank wide
  exact (Nat.le_add_right _ _).trans_lt gain

theorem known_unique (bank : P1_7.Bank) (reserve degree weight seed otherWeight : ℕ)
    {h lo hi : ℕ} (hh : 0 < h) (hmax : h ≤ 131070) (hlo : lo ≤ h) (hhi : h ≤ hi)
    (narrow : bank.shape.J < 131071 - hi) (rank : P3_7_1.BankOK bank)
    (charU : bank.shape.U < K1.p) (wide : HelperSource.WidthGuard bank 179720 h reserve)
    (certificate : Triangular ⟨bank, reserve, degree+1, 2, weight+otherWeight, seed+1⟩ lo hi)
    {D : PoleData h} (Crt : CRTLift D) (w : K1.I → L) {G : Jet}
    (phys : HelperPhysicalModel.Model Crt G)
    (known : Common (restricted ⟨bank, reserve, degree+1, 2, weight+otherWeight, seed+1⟩ Crt w) G)
    (jd : degree ≤ jetDegree G)
    (wd : weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : seed ≤ seedDegree G) (other : otherWeight ≤ 131071 - h - 1) :
    ∀ Q₁ Q₂,
      Common (restricted ⟨bank, reserve, degree+1, 2, weight+otherWeight, seed+1⟩ Crt w) Q₁ →
      Common (restricted ⟨bank, reserve, degree+1, 2, weight+otherWeight, seed+1⟩ Crt w) Q₂ →
      IsRelPrime Q₁ Q₂ → False := by
  apply HelperKnownPrime.unique_from_known known
  intro H common cop
  have gain := triangle_positive ⟨bank, reserve, degree+1, 2, weight+otherWeight, seed+1⟩
    hh hlo hhi narrow (by decide : 0 < (2 : ℕ)) certificate
  exact HelperKnownPrime.not_coprime hh hmax Crt w bank known common cop phys other jd wd ud
    charU rank.moment.2 ((Nat.zero_le _).trans_lt wide) wide.le rank.nodes rank.moment.1 gain

/-- Strip the named common prime, retaining its identity for the rescue branch. -/
theorem prepare_known {ι : Type*} [Fintype ι] (P : ι → Jet) (s : ι → Shape) (ks : ι → ℕ)
    (V : Submodule FX Jet) (hs : Shape) {G : Jet} (known : Common V G)
    (proper : ∀ i, P i ≠ 0) (caps : ∀ i, RowCaps (P i) (s i))
    (nonzero : ∃ H∈V, H ≠ 0) (vcaps : ∀ H∈V, RowCaps H hs)
    (unique : ∀ Q₁ Q₂, Common V Q₁ → Common V Q₂ → IsRelPrime Q₁ Q₂ → False) :
    ∃ out : Prepared P s ks V hs, out.exception = G := by
  classical
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
  choose free eq avoid using fun i =>
    (FiniteMultiplicity.of_prime_left known.1.prime (proper i)).exists_eq_pow_mul_and_not_dvd
  have fac (i : ι) : ∃ n : ℕ, P i = G ^ n * free i := ⟨_, eq i⟩
  have nf (i : ι) : free i ≠ 0 := right_ne_zero_of_mul (eq i ▸ proper i)
  have choose_helper (i : ι) (Q₁ : Jet) (irr : Irreducible Q₁) (dvd : Q₁ ∣ free i)
      (pos : 0 < Q₁.natDegree) (seed : K1_14_2.UsesSeed Q₁) :
      ∃ H∈V, ¬ Q₁ ∣ H := by
    by_contra! all
    have x : Common V Q₁ := ⟨irr, pos, seed, all⟩
    by_cases same : G ∣ Q₁
    · exact avoid i (same.trans dvd)
    · exact unique G Q₁ known x (known.1.isRelPrime_iff_not_dvd.mpr same)
  obtain ⟨H, mem, nh, noMove⟩ := HelperPrefix.one_helper free ks V nonzero nf choose_helper
  refine ⟨⟨G, Or.inr known, free, H, mem, nh, nf, fac, ?_,
    fun i => power_caps nh (vcaps H mem) _, noMove, ?_⟩, rfl⟩
  · intro i
    exact divisor_caps (proper i) (caps i)
      ((dvd_mul_left (free i) (G ^ _)).trans (dvd_of_eq (eq i).symm))
  · intro i J prime regular r a fit hp hc
    rw [eq i] at hp
    have unit : toJet (G ^ multiplicity G (P i)) ∉ J := by
      rw [map_pow]
      exact fun bad => regular (prime.mem_of_pow_mem _ bad)
    exact ⟨native_strip prime r unit hp, native_power (hc H mem) fit⟩

end
end Lower6960.EarlyJoinBridgeKnownHelper
end Z6969Source0583

section Z6969Source0584
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000

namespace Lower6960.EarlyJoinBridgeMain
noncomputable section

open K1_14 (Jet Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open P1_7_4 (ODEGuard Mass degreeVector introJump introWeight pairedCap)
open HelperPrefix (timesShape)
open HelperSource (cutoffCount WidthGuard)
open Research6969
open Checkpoint.MidJoinStockWindow
open Research6966

abbrev terminalShape : Shape := ⟨3000, 4184, 900, 530820⟩

structure Plan where
  last : ℕ
  reserve : Fin (last + 1) → ℕ
  bank : Fin (last + 1) → P1_7.Bank
  head : Request
  introIndices : List (Fin (last + 1))
  historyValues : List Mass

namespace Plan

abbrev count (s : Plan) : ℕ := s.last+1

def copies (s : Plan) (i : Fin s.count) : ℕ :=
  (s.reserve i + (s.head.reserve+1)) / (s.head.reserve+1)

def freeShape (s : Plan) (i : Fin s.count) : Shape := (s.bank i).shape

def movingShape (s : Plan) (i : Fin s.count) : Shape := timesShape (s.copies i) s.head.bank.shape

def stage (s : Plan) (i : Fin s.count) : P1_7.Stage :=
  ⟨s.reserve i, s.bank i, ⟨s.movingShape i, 0, 0⟩⟩

def cutShape (s : Plan) (i : ℕ) : Shape :=
  if hi : i+1 < s.count then HighCore82258_3.envelope (s.stage ⟨i+1,hi⟩) else terminalShape

theorem cutShape_fit (s : Plan) (i : ℕ) : (s.cutShape i).J ≤ (s.cutShape i).B := by
  unfold cutShape
  split
  · exact Nat.le_add_left _ _
  · decide

def introAccount (s : Plan) (k : Fin 4) : List (Fin s.count) → (Fin 3→ℕ) → (Fin 3→ℕ) → ℕ
  | [], cap, old => introJump cap old (s.movingShape 0) k +
      K1_14_2_2_2.ordinaryBudget (cap 2) (cap 0) k
  | i::rest, cap, old =>
      let r := s.freeShape i
      introJump cap old r k + s.introAccount k rest
        (fun j => min (cap j) (degreeVector r j/(s.reserve i+1)))
        (fun j => max (old j) (introWeight r k j))

def initialCap (s : Plan) (k : Fin 4) : ℕ :=
  s.introAccount k s.introIndices (degreeVector (s.freeShape 0)) (fun _ => 0)

def initialMass (s : Plan) : Mass := fun k => s.initialCap k

def history (s : Plan) (i : ℕ) : Mass := s.historyValues.getD i s.initialMass

def freeCutoff (s : Plan) (h : ℕ) (i : Fin s.count) : ℕ :=
  cutoffCount (s.bank i).shape 179720 h (s.reserve i) - 1

abbrev helperCutoff (s : Plan) (h : ℕ) : ℕ := top s.head h - 1

structure Valid (s : Plan) : Prop where
  reserve_pos : ∀ i : Fin s.count, 0 < i.val → 0 < s.reserve i
  reserve_small : ∀ i, s.reserve i < K1.p
  free_ode_guard : ∀ i, ODEGuard (s.freeShape i).B (s.freeShape i).J
  moving_ode_guard : ∀ i, ODEGuard (s.movingShape i).B (s.movingShape i).J
  free_seed_small : ∀ i, (s.freeShape i).U < K1.p
  moving_seed_small : ∀ i, (s.movingShape i).U < K1.p
  initial_small : ∀ k, s.initialCap k < K1.p
  history_zero : ∀ k, s.history 0 k = s.initialMass k
  history_step : ∀ (i : Fin s.last) k,
    let j : Fin s.count := ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩
    min (s.history i.val k)
      (pairedCap (s.freeShape j) (s.movingShape j) (s.reserve j) true k) ≤
        s.history (i.val+1) k

structure Sources (s : Plan) (first last : ℕ) (outer : P1_7.Bank) (extra a low floor : ℕ) : Prop where
  free : ∀ i, Stock6971Sources.Free first (s.reserve i) (s.bank i)
  rank : P3_7_1.BankOK s.head.bank
  width : WidthGuard s.head.bank 179720 first s.head.reserve
  reserve_fit : 2*s.head.reserve ≤ s.head.bank.shape.B
  narrow : s.head.bank.shape.J < 131071-last
  seed_small : s.head.bank.shape.U < K1.p
  same_m : s.head.bank.shape.m = outer.shape.m
  same_ord : s.head.bank.shape.B = outer.shape.B
  same_slope : s.head.bank.shape.J = outer.shape.J
  seed_le : s.head.bank.shape.U ≤ outer.shape.U
  reserve_le : 10 ≤ s.head.reserve
  level : s.head.jet = a+1
  slope : s.head.slope = 2
  weight : s.head.weight = floor + extra
  seed : s.head.seed = low+1
  extra_fit : extra ≤ 131071-last-1
  degree : 0 < a
  physical : ∃ ends, Cover (Triangular s.head) last first ends

end Plan

end
end Lower6960.EarlyJoinBridgeMain
end Z6969Source0584

section Z6969Source0585
set_option autoImplicit true
set_option Elab.async false


set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

namespace Lower6960.EarlyJoinBridgeMain
noncomputable section

variable {sched : Plan}
local notation "freeShape" => (Plan.freeShape sched)
local notation "movingShape" => (Plan.movingShape sched)
local notation "copies" => (Plan.copies sched)
local notation "reserve" => (Plan.reserve sched)
local notation "introAccount" => (Plan.introAccount sched)
local notation "introIndices" => (Plan.introIndices sched)
local notation "initialCap" => (Plan.initialCap sched)
local notation "cutShape" => (Plan.cutShape sched)
local notation "stage" => (Plan.stage sched)
local notation "cutShape_fit" => (Plan.cutShape_fit sched)

open Finset Polynomial
open K1 (I K)
open K1_14 (L Shape Jet jetAt seedHasse)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL)
open K1_14_2 (Ambient toJet jetMarkHom)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart)
open K1_14_2_2R (chainCompatible)
open HelperPrefix (timesShape)
open MainPrefixSource (hasse_at_mark)
open Mid6971RescueGeometry (Model Family word OnMark contact_at_mark zero_of_contact)
open DifferentialContact (Native)
open PrefixRows (Prepared)
open P1_7_4 (ODEGuard degreeVector introJump introWeight)
open scoped Classical

structure Rows (sched : Plan) {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) where
  valid : sched.Valid
  source : Fin sched.count→Jet
  out : Prepared source sched.freeShape sched.copies
    (evaluated Crt (word M) sched.head.bank.shape (sched.helperCutoff M.overhead.toNat)) sched.head.bank.shape
  contact : ∀ i γ, γ∈Γ → jetAt out.exception (M.label γ) (F.scalar γ)≠0 →
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (sched.reserve i+1) (out.free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (sched.reserve i+1) (out.helper^sched.copies i)
  fixedFree : ∀ i, FixedPart (out.free i) (sched.freeShape i)
  fixedMoving : ∀ i, FixedPart (out.helper^sched.copies i) (sched.movingShape i)


theorem rows_from_prepared {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (valid : sched.Valid)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (P : Fin sched.count → Jet)
    (inside : ∀ i, P i ∈ evaluated Crt (word M) (freeShape i) (sched.freeCutoff M.overhead.toNat i))
    (free_width : ∀ i, sched.freeCutoff M.overhead.toNat i + 2*M.overhead.toNat*reserve i <
      (freeShape i).m*179720)
    (head_width : sched.helperCutoff M.overhead.toNat+2*M.overhead.toNat*sched.head.reserve <
      sched.head.bank.shape.m*179720)
    (out : Prepared P freeShape copies
      (evaluated Crt (word M) sched.head.bank.shape (sched.helperCutoff M.overhead.toNat))
      sched.head.bank.shape) :
    ∃ R : Rows sched F Crt, R.out.exception = out.exception := by
  refine ⟨⟨valid,P,out,?_,?_,?_⟩, rfl⟩
  · intro i γ mem regular
    have modulus : 0 < sched.head.reserve+1 := by omega
    have fit : reserve i+1 ≤ copies i*(sched.head.reserve+1) := by
      dsimp only [Plan.copies]
      have div := Nat.mod_add_div (reserve i + (sched.head.reserve+1)) (sched.head.reserve+1)
      have bound := Nat.mod_lt (reserve i + (sched.head.reserve+1)) modulus
      rw [Nat.mul_comm]
      omega
    refine out.contacts i _ (RingHom.ker_isPrime _) ?_ (reserve i+1) (sched.head.reserve+1) fit ?_ ?_
    · intro van
      apply regular
      simpa only [K1_14_2.eval_toJet] using RingHom.mem_ker.mp van
    · exact contact_at_mark F Crt noPole residues (inside i) (free_width i) γ mem
    · intro H hm
      exact contact_at_mark F Crt noPole residues hm head_width γ mem
  · intro i
    exact Classical.choice (K1_14_2_2_1.proof _ _ (out.free_ne i) (out.free_caps i))
  · intro i
    exact Classical.choice (K1_14_2_2_1.proof _ _ (pow_ne_zero _ out.helper_ne) (out.moving_caps i))

def Rows.marks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) : Finset K :=
  Γ.filter (fun γ=>jetAt R.out.exception (M.label γ) (F.scalar γ)≠0)

def Rows.family {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) : Family M R.marks :=
  ⟨F.scalar,fun γ hγ=>F.mark γ (mem_filter.mp hγ).1,F.distinct.mono (filter_subset _ _)⟩

theorem Rows.main_contact {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt)
    (i : Fin sched.count) (γ : K) (mem : γ∈R.marks) :
    Native (RingHom.ker (jetMarkHom (M.label γ) (R.family.scalar γ))) (reserve i+1) (R.out.free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label γ) (R.family.scalar γ))) (reserve i+1) (R.out.helper^copies i) :=
  R.contact i γ (mem_filter.mp mem).1 (mem_filter.mp mem).2

theorem Rows.intro_tests {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt)
    (i : Fin sched.count) (j : Fin 2) (a : ℕ) (ha : a≤reserve i) (γ : K) (mem : γ∈R.marks) :
    jetAt (seedHasse j a (R.out.free i)) (M.label γ) (R.family.scalar γ)=0 :=
  hasse_at_mark (R.main_contact i γ mem).1 j a ha (ha.trans_lt (R.valid.reserve_small i))

def Rows.Passes {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt)
    (i : Fin sched.count) (J : Ideal Ambient) : Prop :=
  orderOn J (R.out.free i) (reserve i+1) ∧
  orderOn J (R.out.helper^copies i) (reserve i+1) ∧ chainCompatible (R.out.free i) (R.out.helper^copies i) J

theorem Rows.failed_cut {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt)
    (i : Fin sched.count) {J : Ideal Ambient} (active : Active J) (dualJ : dual J) (fail : ¬R.Passes i J) :
    ∃ C : Jet,(RowCaps C (freeShape i) ∨ RowCaps C (movingShape i)) ∧ toJet C∉J ∧
      ∀ γ∈R.marks,OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ)=0 := by
  rcases PrefixStage.order_or_cut active dualJ (R.valid.reserve_small i) (R.out.free_caps i) (R.out.moving_caps i)
    (pow_ne_zero _ R.out.helper_ne) (R.valid.moving_ode_guard i).jpos with passes | ⟨C,cap,proper,zero⟩
  · exact (fail passes).elim
  · refine ⟨C,cap,proper,?_⟩
    intro γ hγ on
    obtain ⟨free,moving⟩ := R.main_contact i γ hγ
    exact zero _ _ on free moving




set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

open Finset Polynomial
open K1 (K)
open K1_14 (Shape Jet Seeds FX jetAt graphEval seedHasse atX)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient OnJet ODE fixedAt)
open K1_14_2_2 (RowCaps Active dual Fits FixedPart fixedOn mass sectionDegree sum_union_le ordinateIncl ODECaps)
open K1_14_2_2_2 (ordinaryBudget ordinate_eq length_le_mass)
open K1_14_3 (NoMovingCommon SeedCover joinCovers joinCovers_covers joinCovers_degree joinCovers_points)
open P1_7_4 (degreeVector introJump introWeight)
open P1_7_4_1 (SectionGeometry IntroFactors factorDegree factorMass factorMass_mono factorTariff
  weightedDegree tariff_step ordinary_charge residual_tariff collect proper_cover own_J_le_B own_caps retained_mass
  Stripped initial_factors strip)
open Mid6971RescueGeometry (Model Family OnMark label_injective zero_of_contact)
open P1_7_4_1 (irreducible_cut terminal_piece)
open P0_10R_1 (seed_projection)
open scoped Classical BigOperators

private theorem intro_components (good : sched.Valid)
    {P Q : Jet} (hQ : Q ≠ 0) (hnc : NoMovingCommon P Q)
    (hQc : RowCaps Q (movingShape 0)) (later : Fin sched.count → Jet)
    (rows : ∀ i, later i ≠ 0 ∧ RowCaps (later i) (freeShape i)) :
    ∀ (is : List (Fin sched.count)),
    ∀ (D : Finset Jet) (cap : Fin 3 → ℕ), IntroFactors P D → (∀ j, factorMass D j ≤ cap j) →
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧
      (∀ k old, mass S k ≤ introAccount k is cap old + weightedDegree old D) ∧
      ∀ z R, (∀ i ∈ is, ∀ j a, a ≤ reserve i →
        jetAt (seedHasse j a (later i)) z R = 0) →
        jetAt Q z R = 0 → (∃ f ∈ D, jetAt f z R = 0) → ∃ I ∈ S, OnJet I z R := by
  classical
  intro is
  induction is with
  | nil =>
    intro D cap hD hcap
    let t := movingShape 0
    have gt := good.moving_ode_guard 0
    obtain ⟨S, hG, hS, hC⟩ := collect D
      (fun f k => factorTariff t k f + ordinaryBudget (factorDegree f 2) (factorDegree f 0) k)
      (fun f z R => jetAt f z R = 0 ∧ jetAt Q z R = 0)
      (terminal_piece hD hnc hQc gt.jb gt.small hQ)
    refine ⟨S, hG, ?_, ?_⟩
    · intro k old
      have hstep := tariff_step (Finset.empty_subset D) cap old t k hcap
      simp only [Finset.sdiff_empty, weightedDegree, factorMass, Finset.sum_empty,
        mul_zero, Finset.sum_const_zero, Nat.add_zero] at hstep
      have hsum := Nat.add_le_add hstep (ordinary_charge D cap hcap k)
      calc
        _ ≤ ∑ f ∈ D, (factorTariff t k f +
            ordinaryBudget (factorDegree f 2) (factorDegree f 0) k) := hS k
        _ ≤ (weightedDegree old D + introJump cap old t k) +
            ordinaryBudget (cap 2) (cap 0) k := by
          rw [Finset.sum_add_distrib]
          exact hsum
        _ = _ := by
          simp only [Plan.introAccount]
          ac_rfl
    · intro z R _ hq ⟨f, hf, hz⟩
      exact hC f hf z R ⟨hz, hq⟩
  | cons i is ih =>
    intro D cap hD hcap
    let s := freeShape i
    let r := reserve i
    let T := D.filter fun f => ∀ j a, a ≤ r → f ∣ seedHasse j a (later i)
    have hT : T ⊆ D := Finset.filter_subset _ _
    have gt := good.free_ode_guard i
    obtain ⟨hrow, hc⟩ := rows i
    have hTcap (j : Fin 3) :
        factorMass T j ≤ min (cap j) (degreeVector s j / (r+1)) :=
      le_min ((factorMass_mono hT j).trans (hcap j))
        (retained_mass (hD.mono hT) hrow hc (good.free_seed_small i) r
          (fun f hf => (Finset.mem_filter.mp hf).2) j)
    obtain ⟨laterCover, hLaterGeom, hLaterCap, hLater⟩ :=
      ih T _ (hD.mono hT) hTcap
    obtain ⟨discard, hDiscardGeom, hDiscardCap, hDiscard⟩ :=
      collect (D \ T) (fun f k => factorTariff s k f)
        (fun f z R => jetAt f z R = 0 ∧
          ∀ j a, a ≤ r → jetAt (seedHasse j a (later i)) z R = 0) (by
        intro f hf
        obtain ⟨hfD, hfT⟩ := Finset.mem_sdiff.mp hf
        have hn : ¬ ∀ j a, a ≤ r → f ∣ seedHasse j a (later i) :=
          fun hall => hfT (Finset.mem_filter.mpr ⟨hfD, hall⟩)
        push Not at hn
        obtain ⟨j, a, ha, hd⟩ := hn
        have hirr := (hD.factors f hfD).1
        obtain ⟨S, hG, hF, hC⟩ := proper_cover (irreducible_cut hirr hd)
          (own_J_le_B hirr.ne_zero) gt.jb (own_caps f) (P1_7_4_1_2.proof s (later i) hc j a)
        exact ⟨S, hG, fun k => (hF k).trans_eq (residual_tariff f s gt.jb k),
          fun z R hr => hC z R hr.1 (hr.2 j a ha)⟩)
    refine ⟨discard ∪ laterCover, ?_, ?_, ?_⟩
    · intro I hI
      exact (Finset.mem_union.mp hI).elim (hDiscardGeom I) (hLaterGeom I)
    · intro k old
      let w := fun j => max (old j) (introWeight s k j)
      let newCap := fun j => min (cap j) (degreeVector s j / (r+1))
      have hstep := tariff_step hT cap old s k hcap
      calc
        _ ≤ mass discard k + mass laterCover k := sum_union_le (fun I => sectionDegree I k) _ _
        _ ≤ (∑ f ∈ D \ T, factorTariff s k f) +
            (introAccount k is newCap w + weightedDegree w T) :=
          Nat.add_le_add (hDiscardCap k) (hLaterCap k w)
        _ = introAccount k is newCap w +
            ((∑ f ∈ D \ T, factorTariff s k f) + weightedDegree w T) := by ac_rfl
        _ ≤ introAccount k is newCap w + (weightedDegree old D + introJump cap old s k) :=
          Nat.add_le_add_left hstep _
        _ = _ := by
          change _ = (introJump cap old s k + introAccount k is newCap w) + weightedDegree old D
          ac_rfl
    · intro z R hder hq ⟨f, hf, hz⟩
      by_cases h : f ∈ T
      · obtain ⟨I, hI, hMark⟩ := hLater z R
          (fun l hl => hder l (List.mem_cons_of_mem _ hl)) hq ⟨f, h, hz⟩
        exact ⟨I, Finset.mem_union_right _ hI, hMark⟩
      · obtain ⟨I, hI, hMark⟩ := hDiscard f (Finset.mem_sdiff.mpr ⟨hf, h⟩) z R
          ⟨hz, hder i (List.mem_cons_self ..)⟩
        exact ⟨I, Finset.mem_union_left _ hI, hMark⟩

def Rows.fixedMarksOf {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) (G : ODE) : Finset K :=
  R.marks.filter (fun γ=>fixedAt G (R.family.scalar γ)=0)

def Rows.fixedMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) : Finset K :=
  (univ : Finset (Fin sched.count)).biUnion (fun i=>
    R.fixedMarksOf (R.fixedFree i).equation ∪ R.fixedMarksOf (R.fixedMoving i).equation)

theorem Rows.mem_fixed_free {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin sched.count)
    (root : fixedAt (R.fixedFree i).equation (R.family.scalar γ)=0) : γ∈R.fixedMarks :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ (mem_filter.mpr ⟨mark,root⟩)⟩

theorem Rows.mem_fixed_moving {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin sched.count)
    (root : fixedAt (R.fixedMoving i).equation (R.family.scalar γ)=0) : γ∈R.fixedMarks :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ (mem_filter.mpr ⟨mark,root⟩)⟩

def Rows.Clean {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) (J : Ideal Ambient) : Prop :=
  ∀ i, ¬ fixedOn (R.fixedFree i).equation J ∧ ¬ fixedOn (R.fixedMoving i).equation J

private theorem Rows.fixed_of_not_clean {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt)
    {J : Ideal Ambient} {γ : K} (mark : γ∈R.marks) (on : OnMark R.family J γ)
    (bad : ¬R.Clean J) : γ∈R.fixedMarks := by
  by_contra absent
  apply bad
  intro i
  constructor
  · intro h
    apply absent (R.mem_fixed_free mark i ?_)
    simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on h)
  · intro h
    apply absent (R.mem_fixed_moving mark i ?_)
    simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on h)

private theorem Rows.sections {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) :
    ∃ S : Finset (Ideal Ambient),SectionGeometry S ∧ Fits S initialCap ∧
      ∃ content : Seeds, content≠0 ∧ content.totalDegree≤(freeShape 0).U ∧
      ∀ γ∈R.marks,γ∈R.fixedMarks ∨ graphEval (M.label γ) content=0 ∨ ∃ J∈S,OnMark R.family J γ := by
  obtain ⟨a⟩ := strip (R.out.free_ne 0) (R.out.free_caps 0) (R.fixedFree 0)
  obtain ⟨A,hA,hcap,hroot⟩ := initial_factors a
  obtain ⟨S,geom,fit,cover⟩ := intro_components R.valid (pow_ne_zero _ R.out.helper_ne)
    (R.out.no_moving 0) (R.out.moving_caps 0) R.out.free
    (fun i=>⟨R.out.free_ne i,R.out.free_caps i⟩) introIndices A _ hA hcap
  refine ⟨S,geom,?_,a.content,a.content_ne,a.content_le,?_⟩
  · intro k
    simpa only [Plan.initialCap,weightedDegree,zero_mul,Finset.sum_const_zero,Nat.add_zero] using fit k (fun _=>0)
  · intro γ hγ
    obtain ⟨p,q⟩ := R.main_contact 0 γ hγ
    rcases a.covers _ _ (zero_of_contact p) with hs | hf | hp
    · exact Or.inr (Or.inl hs)
    · exact Or.inl (R.mem_fixed_free hγ 0 hf)
    · exact Or.inr (Or.inr (cover _ _ (fun i _ j r hr=>R.intro_tests i j r hr γ hγ)
        (zero_of_contact q) (hroot _ _ hp)))

structure Initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) where
  seed : SeedCover
  seed_cap : seed.curve.totalDegree ≤ initialCap 2
  seed_points : seed.points.card ≤ initialCap 3
  ordinates : Finset FX
  ordinate_cap : ordinates.card ≤ initialCap 0
  content : Seeds
  content_ne : content≠0
  content_cap : content.totalDegree≤(freeShape 0).U
  rankExit : Finset (Ideal Ambient)
  parents : Finset (Ideal Ambient)
  fits : Fits (rankExit∪parents) initialCap
  disjoint : Disjoint rankExit parents
  rank_geom : ∀ J∈rankExit,Active J ∧ ¬dual J
  parent_geom : ∀ J∈parents,Active J ∧ dual J ∧ J.height=2 ∧ R.Clean J
  covers : ∀ γ∈R.marks,γ∈R.fixedMarks ∨ graphEval (M.label γ) content=0 ∨
    seed.Covers (M.label γ) ∨ atX (R.family.scalar γ)∈ordinates ∨
      (∃ J∈rankExit,OnMark R.family J γ) ∨ ∃ J∈parents,OnMark R.family J γ

/-- Form the initial affine section cover, remove fixed-factor marks, and
split the remaining active parents at the actual rank-exit index zero. -/
theorem Rows.initial_cover {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows sched F Crt) :
    Nonempty (Initial R) := by
  obtain ⟨S,geom,fit,content,cn,cc,cover⟩ := R.sections
  let noSeeds := S.filter (fun J=>sectionDegree J 0=0)
  let constY := S.filter (fun J=>0<sectionDegree J 0 ∧
    ¬Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let active := S.filter (fun J=>0<sectionDegree J 0 ∧
    Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let rank := active.filter (fun J=>R.Clean J ∧ ¬dual J)
  let parents := active.filter (fun J=>R.Clean J ∧ dual J)
  have geomActive (J : Ideal Ambient) (mem : J∈active) : Active J ∧ J.height=2 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,height,finite⟩ := geom J hin
    have small (k : Fin 4) := (length_le_mass hin k).trans_lt ((fit k).trans_lt (R.valid.initial_small k))
    exact ⟨⟨prime,dim,finite.seeds,finite.ordinate,finite.mixed,finite.jets,
      ⟨seedPos,small 0⟩,small 2,small 3,ord⟩,height⟩
  have seed_exists (J : Ideal Ambient) (mem : J∈noSeeds) :
      ∃ C : SeedCover,C.curve.totalDegree≤sectionDegree J 2 ∧ C.points.card≤sectionDegree J 3 ∧
        ∀ z T,OnJet J z T → C.Covers z := by
    obtain ⟨hin,zero⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,_,finite⟩ := geom J hin
    exact seed_projection J prime dim finite zero
  let seedImage (J : Ideal Ambient) : SeedCover :=
    if mem : J∈noSeeds then Classical.choose (seed_exists J mem) else ⟨1,one_ne_zero,∅⟩
  have seed_spec (J : Ideal Ambient) (mem : J∈noSeeds) :
      (seedImage J).curve.totalDegree≤sectionDegree J 2 ∧
        (seedImage J).points.card≤sectionDegree J 3 ∧
        ∀ z T,OnJet J z T → (seedImage J).Covers z := by
    simpa only [seedImage,dite_eq_left mem] using Classical.choose_spec (seed_exists J mem)
  let onY (J : Ideal Ambient) :=
    (R.marks.filter (OnMark R.family J)).image fun γ=>atX (R.family.scalar γ)
  have ordinate_bound (J : Ideal Ambient) (mem : J∈constY) : (onY J).card≤sectionDegree J 0 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    apply le_trans (b:=1) _ seedPos
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hy
    obtain ⟨δ,hδ,rfl⟩ := mem_image.mp hz
    exact ordinate_eq (geom J hin).1 ord (mem_filter.mp hγ).2 (mem_filter.mp hδ).2
  refine ⟨⟨joinCovers noSeeds seedImage,?_,?_,constY.biUnion onY,?_,content,cn,cc,
    rank,parents,?_,?_,?_,?_,?_⟩⟩
  · exact (joinCovers_degree _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).1).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 2).trans (fit 2)))
  · exact (joinCovers_points _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).2.1).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 3).trans (fit 3)))
  · exact card_biUnion_le.trans ((sum_le_sum ordinate_bound).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 0).trans (fit 0)))
  · apply K1_14_2_2.fits_mono _ fit
    exact union_subset ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))
  · exact disjoint_left.mpr fun _ a b=>(mem_filter.mp a).2.2 (mem_filter.mp b).2.2
  · intro J mem
    exact ⟨(geomActive J (mem_filter.mp mem).1).1,(mem_filter.mp mem).2.2⟩
  · intro J mem
    obtain ⟨hin,c,d⟩ := mem_filter.mp mem
    obtain ⟨act,ht⟩ := geomActive J hin
    exact ⟨act,d,ht,c⟩
  · intro γ hγ
    rcases cover γ hγ with fixed | seed | ⟨J,hin,on⟩
    · exact Or.inl fixed
    · exact Or.inr (Or.inl seed)
    · by_cases z : sectionDegree J 0=0
      · have mem : J∈noSeeds := mem_filter.mpr ⟨hin,z⟩
        exact Or.inr (Or.inr (Or.inl (joinCovers_covers mem ((seed_spec J mem).2.2 _ _ on))))
      · by_cases ord : Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl)
        · have mem : J∈active := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
          by_cases clean : R.Clean J
          · by_cases d : dual J
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨J,mem_filter.mpr ⟨mem,clean,d⟩,on⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨J,mem_filter.mpr ⟨mem,clean,d⟩,on⟩))))
          · exact Or.inl (R.fixed_of_not_clean hγ on clean)
        · have mem : J∈constY := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
          exact Or.inr (Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨J,mem,
            mem_image.mpr ⟨γ,mem_filter.mpr ⟨hγ,on⟩,rfl⟩⟩))))

theorem Initial.rank_ode {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    ∃ E : ODE, ODECaps E (mass ini.rankExit 2) (mass ini.rankExit 1) ∧
      ∀ γ∈R.marks,(∃ J∈ini.rankExit,OnMark R.family J γ) → fixedAt E (R.family.scalar γ)=0 := by
  obtain ⟨E,caps,roots⟩ := P1_7_4.rank_equation ini.rankExit ini.rank_geom le_rfl le_rfl
  refine ⟨E,caps,?_⟩
  rintro γ _ ⟨J,hJ,on⟩
  simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on (roots J hJ))




set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

open Finset Polynomial
open K1 (K I)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated evaluated_shape nodeL)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (RowCaps Active dual mass mass_mono sectionDegree CutCover weight dot
  emptyCut joinCuts joinCuts_cost sum_dot)
open K1_14_3 (Surface Parent)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open P1_7_4 (Mass massQ massQ_mono pairedCap)
open Mid6971RescueGeometry (Model Family OnMark OnSurface word contact_at_mark zero_of_contact)
open HighCore82258_3 (envelope_caps)
open Lower6960.Mid6971RescueGeometry (proper_cut)
open scoped Classical BigOperators

def terminalCutoff : ℕ := terminalShape.m*179720-1
def TerminalFits (s : Shape) : Prop :=
  0<s.m ∧ s.B≤terminalShape.B ∧ s.J≤terminalShape.J ∧ s.U≤terminalShape.U
def TerminalPass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I→L) (J : Ideal Ambient) : Prop :=
  ∀ s, TerminalFits s → ∀ P∈evaluated Crt w s (s.m*179720-1),toJet P∈J

/-- A parent that fails any terminal bank provides a proper row inside
the single envelope used by the geometric cut bill. -/
theorem terminal_failure {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I→L)
    {J : Ideal Ambient} (failed : ¬ TerminalPass Crt w J) :
    ∃ (s : Shape) (P : Jet), 0<s.m ∧ P∈evaluated Crt w s (s.m*179720-1) ∧
      RowCaps P terminalShape ∧ toJet P∉J := by
  classical
  unfold TerminalPass at failed
  push Not at failed
  obtain ⟨s,⟨sm,sb,sj,su⟩,P,inside,proper⟩ := failed
  refine ⟨s,P,sm,inside,?_,proper⟩
  intro j i nz
  obtain ⟨b,v,u⟩ := evaluated_shape Crt w inside j i nz
  exact ⟨b.trans sb,v.trans sj,u.trans su⟩

def SurfacePass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I→L) (q : Surface) : Prop :=
  ∀ s, TerminalFits s → ∀ P∈evaluated Crt w s (s.m*179720-1),P∈q.asIdeal

theorem SurfacePass.original {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {w : I→L}
    {q : Surface} (pass : SurfacePass Crt w q) :
    ∀ P∈evaluated Crt w terminalShape terminalCutoff,P∈q.asIdeal :=
  pass terminalShape ⟨by decide,le_rfl,le_rfl,le_rfl⟩
def Initial.kept {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) :=
  ini.parents.filter (fun J=>∀ i : Fin sched.count,0 < i.val → i.val≤n → R.Passes i J)

theorem Initial.kept_zero {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    ini.kept 0=ini.parents := by
  ext J
  constructor
  · exact fun h=>(mem_filter.mp h).1
  · intro h
    apply mem_filter.mpr
    refine ⟨h,fun i pos zero=>?_⟩
    omega

theorem Initial.kept_anti {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    Antitone ini.kept := by
  intro m n le J mem
  obtain ⟨p,pass⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨p,fun i hi hm=>pass i hi (hm.trans le)⟩

theorem Initial.kept_geom {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    {n : ℕ} {J : Ideal Ambient} (mem : J∈ini.kept n) :
    Active J ∧ dual J ∧ J.height=2 ∧ R.Clean J :=
  ini.parent_geom J (mem_filter.mp mem).1

def Initial.final {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    Finset (Ideal Ambient) :=
  (ini.kept sched.last).filter (TerminalPass Crt (word M))

def Initial.live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) := if n<sched.count then ini.kept n else ini.final

def Initial.lost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) := ini.live n \ ini.live (n+1)

theorem Initial.live_zero {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    ini.live 0=ini.parents := by
  rw [Initial.live,ite_eq_left (Nat.zero_lt_succ _ : 0<sched.count),ini.kept_zero]

theorem Initial.next_sub {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<sched.count) : ini.live (i+1)⊆ini.live i := by
  by_cases hn : i+1<sched.count
  · simp only [Initial.live,ite_eq_left hi,ite_eq_left hn]
    exact ini.kept_anti (Nat.le_succ _)
  · have eq : i=sched.last := by
      change i < sched.last+1 at hi
      change ¬ i+1 < sched.last+1 at hn
      omega
    subst i
    have hnow : sched.last < sched.count := Nat.lt_succ_self _
    have hnext : ¬ sched.last+1 < sched.count := Nat.lt_irrefl _
    simpa only [Initial.live, ite_eq_left hnow, ite_eq_right hnext, Initial.final] using
      (filter_subset (TerminalPass Crt (word M)) (ini.kept sched.last))

theorem Initial.stage_mass {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (i : Fin sched.count) (hi : 0 < i.val) {n : ℕ} (step : i.val≤n) (k : Fin 4) :
    massQ (ini.kept n) k≤pairedCap (freeShape i) (movingShape i) (reserve i) true k := by
  have s := R.valid.free_ode_guard i
  have t := R.valid.moving_ode_guard i
  apply P1_7_4_2.proof (freeShape i) (movingShape i) (reserve i) true (R.out.free i)
    (R.out.helper^copies i) (R.valid.reserve_pos i hi) (R.valid.reserve_small i) s.small t.small
    (R.valid.free_seed_small i) (R.valid.moving_seed_small i) s.jb t.jb (R.out.free_ne i)
    (pow_ne_zero _ R.out.helper_ne) (R.out.free_caps i) (R.out.moving_caps i)
    (R.out.no_moving i) (R.fixedFree i) (R.fixedMoving i)
  · intro _ J mem
    exact (ini.kept_geom mem).2.1
  · intro J mem
    have geom := ini.kept_geom mem
    have pass := (mem_filter.mp mem).2 i hi step
    have clean := geom.2.2.2 i
    exact ⟨geom.1,pass.2.2,clean.1,clean.2,pass.1,pass.2.1⟩

/-- Every failing parent has a marked cutter with the exact stage envelope.
The terminal failure uses a row of the common full bank. -/
theorem Initial.marked_cutter {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} {J : Ideal Ambient} (hi : i<sched.count) (mem : J∈ini.lost i) :
    ∃ C : Jet,RowCaps C (cutShape i) ∧ toJet C∉J ∧
      ∀ γ∈R.marks,OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ)=0 := by
  obtain ⟨prev,lost⟩ := mem_sdiff.mp mem
  rw [Initial.live,ite_eq_left hi] at prev
  by_cases hn : i+1<sched.count
  · let j : Fin sched.count := ⟨i+1,hn⟩
    have hf : ¬R.Passes j J := by
      intro p
      apply lost
      rw [Initial.live,ite_eq_left hn]
      apply mem_filter.mpr
      refine ⟨(mem_filter.mp prev).1,?_⟩
      intro z hz ht
      by_cases same : z.val=i+1
      · exact (Fin.ext same : z=j) ▸ p
      · exact (mem_filter.mp prev).2 z hz (by omega)
    have geom := ini.kept_geom prev
    obtain ⟨C,cap,proper,zero⟩ := R.failed_cut j geom.1 geom.2.1 hf
    refine ⟨C,?_,proper,zero⟩
    rw [Plan.cutShape,dite_eq_left hn]
    exact envelope_caps (s:=stage j) (R.valid.free_ode_guard j).jb (R.valid.moving_ode_guard j).jb cap
  · have eq : i=sched.last := by
      change i < sched.last+1 at hi
      change ¬ i+1 < sched.last+1 at hn
      omega
    subst i
    have hf : ¬ TerminalPass Crt (word M) J := fun p =>
      by
        apply lost
        change J ∈ (if sched.last+1 < sched.count then ini.kept (sched.last+1) else ini.final)
        rw [ite_eq_right (Nat.lt_irrefl _)]
        exact mem_filter.mpr ⟨prev,p⟩
    obtain ⟨s,C,sm,inside,cap,proper⟩ := terminal_failure Crt (word M) hf
    have sized : RowCaps C (cutShape sched.last) := by
      simpa only [Plan.cutShape, dif_neg (Nat.lt_irrefl _)] using cap
    refine ⟨C,sized,proper,?_⟩
    intro γ hγ _
    apply zero_of_contact (r:=0)
    exact contact_at_mark R.family Crt noPole
      (fun δ hd=>residues δ (mem_filter.mp hd).1) inside
      (by simpa only [Nat.mul_zero,Nat.add_zero] using Nat.sub_lt (Nat.mul_pos sm (by decide : 0<179720)) (by decide : 0<1)) γ hγ

theorem Initial.cutCover {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} (hi : i<sched.count) :
    ∃ C : CutCover,(∀ fee,C.cost fee≤dot (weight (cutShape i) fee) (mass (ini.lost i))) ∧
      ∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
  have oneCut (J : Ideal Ambient) (mem : J∈ini.lost i) :
      ∃ C : CutCover,(∀ fee,C.cost fee≤dot (weight (cutShape i) fee) (sectionDegree J)) ∧
        ∀ γ∈R.marks,OnMark R.family J γ → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
    obtain ⟨P,cap,proper,zero⟩ := ini.marked_cutter noPole residues hi mem
    have prev := (mem_sdiff.mp mem).1
    rw [Initial.live,ite_eq_left hi] at prev
    let sub := R.marks.filter (OnMark R.family J)
    let G : Family M sub :=
      ⟨R.family.scalar,fun γ hγ=>R.family.mark γ (mem_filter.mp hγ).1,
        R.family.distinct.mono (filter_subset _ _)⟩
    obtain ⟨C,cost,cover⟩ := proper_cut G (cutShape i) (cutShape_fit i)
      (ini.kept_geom prev).1 cap proper
      (fun γ hγ=>zero γ (mem_filter.mp hγ).1 (mem_filter.mp hγ).2)
    exact ⟨C,cost,fun γ hγ on=>cover γ (mem_filter.mpr ⟨hγ,on⟩) on⟩
  let C (J : Ideal Ambient) : CutCover :=
    if mem : J∈ini.lost i then Classical.choose (oneCut J mem) else emptyCut
  have spec (J : Ideal Ambient) (mem : J∈ini.lost i) :
      (∀ fee,(C J).cost fee≤dot (weight (cutShape i) fee) (sectionDegree J)) ∧
        ∀ γ∈R.marks,OnMark R.family J γ → γ∈(C J).direct ∨ ∃ Q∈(C J).curves,OnMark R.family Q γ := by
    simpa only [C,dite_eq_left mem] using Classical.choose_spec (oneCut J mem)
  refine ⟨joinCuts (ini.lost i) C,?_,?_⟩
  · intro fee
    exact (joinCuts_cost _ _ _).trans ((sum_le_sum fun J mem => (spec J mem).1 fee).trans_eq (sum_dot _ _))
  · rintro γ hγ ⟨J,mem,on⟩
    rcases (spec J mem).2 γ hγ on with point | ⟨Q,hQ,hmark⟩
    · exact Or.inl (mem_biUnion.mpr ⟨J,mem,point⟩)
    · exact Or.inr ⟨Q,mem_biUnion.mpr ⟨J,mem,hQ⟩,hmark⟩

theorem Initial.retained_or_lost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R)
    {J : Ideal Ambient} (mem : J∈ini.parents) :
    J∈ini.final ∨ ∃ i<sched.count,J∈ini.lost i := by
  by_cases h : ∃ i<sched.count,J∈ini.lost i
  · exact Or.inr h
  · have alive : ∀ n≤sched.count,J∈ini.live n := by
      intro n hn
      induction n with
      | zero => exact ini.live_zero.symm ▸ mem
      | succ n ih =>
        by_contra absent
        exact h ⟨n,by omega,mem_sdiff.mpr ⟨ih (by omega),absent⟩⟩
    exact Or.inl (by simpa [Initial.live] using alive sched.count le_rfl)

theorem Initial.terminal_surfaces_with_origins {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    ∃ S : Finset Surface,(∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q∈S,∃ J∈ini.final,q.asIdeal=J.comap K1_14_2.toJet) ∧
      ∀ γ∈R.marks,(∃ J∈ini.final,OnMark R.family J γ) → ∃ q∈S,OnSurface F q γ := by
  let geom (J : ini.final) := ini.kept_geom (mem_filter.mp J.property).1
  let surface (J : ini.final) := surfaceOf J.val (geom J).1.prime
  let S := ini.final.attach.image surface
  refine ⟨S,?_,?_,?_⟩
  · intro q hq
    obtain ⟨J,_,rfl⟩ := mem_image.mp hq
    have hJ := geom J
    exact ⟨parent_of_dual hJ.1 hJ.2.2.1 hJ.2.1,(mem_filter.mp J.property).2⟩
  · intro q hq
    obtain ⟨J,_,rfl⟩:=mem_image.mp hq
    exact ⟨J.val,J.property,rfl⟩
  · rintro γ _ ⟨J,hJ,on⟩
    let q : ini.final := ⟨J,hJ⟩
    refine ⟨surface q,mem_image.mpr ⟨q,mem_attach _ _,rfl⟩,?_⟩
    intro P mem
    rw [←K1_14_2.eval_toJet]
    exact RingHom.mem_ker.mp (on mem)

theorem Initial.terminal_surfaces {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows sched F Crt} (ini : Initial R) :
    ∃ S : Finset Surface,(∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      ∀ γ∈R.marks,(∃ J∈ini.final,OnMark R.family J γ) → ∃ q∈S,OnSurface F q γ := by
  obtain ⟨S,geom,_,marks⟩:=ini.terminal_surfaces_with_origins
  exact ⟨S,geom,marks⟩





end
end Lower6960.EarlyJoinBridgeMain
end Z6969Source0585

end Merged_CP_EarlyJoinBridgeMainBase

-- merge9 module CP_EarlyJoinBridgeRescueBase
section Merged_CP_EarlyJoinBridgeRescueBase

section Z6969Source0614
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.EarlyJoinBridgeRescue

noncomputable section

open Finset Polynomial
open K1 (I K)
open K1_14 (L FX Shape Jet jetAt atX liftPoly triangle shapeSum)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL)
open K1_14_2 (Ambient OnJet toJet jetMarkHom UsesSeed ODE)
open K1_14_2_2 (RowCaps Active dual Fits mass sectionDegree ordinateIncl ODECaps fixedOn)
open K1_14_2_2_2 (length_le_mass ordinate_eq)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_2_2_4 (pairCap)
open K1_14_3 (SeedCover joinCovers joinCovers_covers joinCovers_degree joinCovers_points)
open Mid6971RescueGeometry (Model Family word OnMark contact_at_mark zero_of_contact)
open DifferentialContact (Native)
open P0_10R_1 (seed_projection section_bound component_height)
open P1_7_4_1 (irreducible_cut)
open Research6966
open Research6966.HelperAvoidance (debitAt triSlots)
open scoped Classical BigOperators

structure Plan where
  count : ℕ
  positive : 0 < count
  primeShape : Shape
  bank : Fin count → P1_7.Bank
  reserve : Fin count → ℕ
  reserve_zero : reserve ⟨0, positive⟩ = 0
  reserve_small : ∀ i, reserve i < K1.p
  prime_fit : primeShape.J ≤ primeShape.B
  stage_fit : ∀ i, (bank i).shape.J ≤ (bank i).shape.B
  initial_small : ∀ k, pairCap primeShape (bank ⟨0, positive⟩).shape k < K1.p
  degree : ℕ
  slopeFloor : ℕ
  physicalFloor : ℕ
  seedFloor : ℕ

namespace Plan

def first (plan : Plan) : Fin plan.count := ⟨0, plan.positive⟩

def initialCap (plan : Plan) : Fin 4 → ℕ :=
  pairCap plan.primeShape (plan.bank plan.first).shape

def top (plan : Plan) (h : ℕ) (i : Fin plan.count) : ℕ :=
  HelperSource.cutoffCount (plan.bank i).shape 179720 h (plan.reserve i)

def cutoff (plan : Plan) (h : ℕ) (i : Fin plan.count) : ℕ :=
  plan.top h i - 1

def surplus (plan : Plan) (h : ℕ) (i : Fin plan.count) : Prop :=
  let bank := plan.bank i
  let W := plan.top h i
  P1_7.debit h bank +
    (∑ d ∈ range W, debitAt bank.shape h W d plan.degree plan.slopeFloor plan.physicalFloor
      (triSlots bank.shape.U plan.seedFloor)) <
    triangle bank.shape.U * shapeSum bank.shape
      (fun q j => W + j - q * (131071 - h))

structure Ready (plan : Plan) (h : ℕ) : Prop where
  hpos : 0 < h
  hmax : h ≤ 131070
  rank : ∀ i, P3_7_1.BankOK (plan.bank i)
  seed_small : ∀ i, (plan.bank i).shape.U < K1.p
  wide : ∀ i, HelperSource.WidthGuard (plan.bank i) 179720 h (plan.reserve i)
  margin : ∀ i, plan.surplus h i

theorem Ready.avoid {plan : Plan} {h : ℕ} (ready : plan.Ready h)
    {D : PoleData h} (Crt : CRTLift D) (w : I → L) {G : Jet}
    (phys : HelperPhysicalModel.Model Crt G) (irr : Irreducible G)
    (slope : 0 < G.natDegree) (seeded : UsesSeed G)
    (degree : plan.degree ≤ jetDegree G) (slopeFloor : plan.slopeFloor ≤ G.natDegree)
    (physicalFloor : plan.physicalFloor ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw)
    (seedFloor : plan.seedFloor ≤ seedDegree G) (i : Fin plan.count) :
    ∃ Q ∈ evaluated Crt w (plan.bank i).shape (plan.cutoff h i), ¬ G ∣ Q := by
  have wide := ready.wide i
  exact Research6966.HelperAvoidance.triangle_avoiding ready.hpos ready.hmax Crt w
    (plan.bank i) phys irr slope seeded (ready.seed_small i) degree slopeFloor physicalFloor
    seedFloor (ready.rank i).moment.2 ((Nat.zero_le _).trans_lt wide) wide.le
    (ready.rank i).nodes (ready.rank i).moment.1 (ready.margin i)

end Plan

private theorem initial_sections {G Q : Jet} {s t : Shape} (irr : Irreducible G)
    (avoid : ¬G∣Q) (gs : RowCaps G s) (qs : RowCaps Q t) (js : s.J≤s.B) (jt : t.J≤t.B) :
    ∃ A : Finset (Ideal Ambient), P1_7_4_1.SectionGeometry A ∧ Fits A (pairCap s t) ∧
      (∀ J∈A,toJet G∈J ∧ toJet Q∈J) ∧
      ∀ z S,jetAt G z S=0 → jetAt Q z S=0 → ∃ J∈A,OnJet J z S := by
  have proper := irreducible_cut irr avoid
  obtain ⟨A,geom,cover⟩ := K1_14_2_2_2_3.proof _ _ proper
  obtain ⟨finite,fit⟩ := section_bound _ _ proper s t js jt gs qs A geom
  refine ⟨A,?_,fit,fun J mem=>(geom J mem).2.2,cover⟩
  intro J mem
  obtain ⟨prime,dim,g,q⟩ := geom J mem
  exact ⟨prime,dim,component_height proper prime dim g q,finite J mem⟩
structure Initial {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (G Q₀ : Jet) (plan : Plan) where
  seeds : SeedCover
  seed_degree : seeds.curve.totalDegree ≤ plan.initialCap 2
  seed_points : seeds.points.card ≤ plan.initialCap 3
  ordinates : Finset FX
  ordinate_card : ordinates.card ≤ plan.initialCap 0
  rankExit : Finset (Ideal Ambient)
  parents : Finset (Ideal Ambient)
  rank_geom : ∀ J∈rankExit,Active J ∧ ¬dual J
  parent_geom : ∀ J∈parents,Active J ∧ dual J ∧ J.height=2 ∧ toJet G∈J ∧ toJet Q₀∈J
  disjoint : Disjoint rankExit parents
  fits : Fits (rankExit∪parents) (plan.initialCap)
  covers : ∀ γ∈Γ,jetAt G (M.label γ) (F.scalar γ)=0 →
    seeds.Covers (M.label γ) ∨ atX (F.scalar γ)∈ordinates ∨
      (∃ J∈rankExit,OnMark F J γ) ∨ ∃ J∈parents,OnMark F J γ
private theorem classify {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {G Q₀ : Jet} {plan : Plan} {A : Finset (Ideal Ambient)}
    (geom : P1_7_4_1.SectionGeometry A) (fit : Fits A (plan.initialCap))
    (rows : ∀ J∈A,toJet G∈J ∧ toJet Q₀∈J)
    (cover : ∀ γ∈Γ,jetAt G (M.label γ) (F.scalar γ)=0 → ∃ J∈A,OnMark F J γ) :
    Nonempty (Initial F G Q₀ plan) := by
  classical
  let noSeeds := A.filter (fun J=>sectionDegree J 0=0)
  let constY := A.filter (fun J=>0<sectionDegree J 0 ∧
    ¬Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let active := A.filter (fun J=>0<sectionDegree J 0 ∧
    Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let rank := active.filter (fun J=>¬dual J)
  let parents := active.filter dual
  have geomActive (J : Ideal Ambient) (mem : J∈active) : Active J ∧ J.height=2 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,height,finite⟩ := geom J hin
    have small (k : Fin 4) := (length_le_mass hin k).trans_lt ((fit k).trans_lt (plan.initial_small k))
    exact ⟨⟨prime,dim,finite.seeds,finite.ordinate,finite.mixed,finite.jets,
      ⟨seedPos,small 0⟩,small 2,small 3,ord⟩,height⟩
  have seed_exists (J : Ideal Ambient) (mem : J∈noSeeds) :
      ∃ C : SeedCover,C.curve.totalDegree≤sectionDegree J 2 ∧ C.points.card≤sectionDegree J 3 ∧
        ∀ z S,OnJet J z S → C.Covers z := by
    obtain ⟨hin,zero⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,_,finite⟩ := geom J hin
    exact seed_projection J prime dim finite zero
  let seedImage (J : Ideal Ambient) : SeedCover :=
    if mem : J∈noSeeds then Classical.choose (seed_exists J mem) else ⟨1,one_ne_zero,∅⟩
  have seed_spec (J : Ideal Ambient) (mem : J∈noSeeds) :
      (seedImage J).curve.totalDegree≤sectionDegree J 2 ∧
        (seedImage J).points.card≤sectionDegree J 3 ∧
        ∀ z S,OnJet J z S → (seedImage J).Covers z := by
    simpa only [seedImage,dite_eq_left mem] using Classical.choose_spec (seed_exists J mem)
  let onY (J : Ideal Ambient) := (Γ.filter (OnMark F J)).image fun γ=>atX (F.scalar γ)
  have ordinate_bound (J : Ideal Ambient) (mem : J∈constY) : (onY J).card≤sectionDegree J 0 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    apply le_trans (b:=1) _ seedPos
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hy
    obtain ⟨δ,hδ,rfl⟩ := mem_image.mp hz
    exact ordinate_eq (geom J hin).1 ord (mem_filter.mp hγ).2 (mem_filter.mp hδ).2
  refine ⟨⟨joinCovers noSeeds seedImage,?_,?_,constY.biUnion onY,?_,rank,parents,?_,?_,?_,?_,?_⟩⟩
  · exact (joinCovers_degree _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).1).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 2).trans (fit 2)))
  · exact (joinCovers_points _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).2.1).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 3).trans (fit 3)))
  · exact card_biUnion_le.trans ((sum_le_sum ordinate_bound).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 0).trans (fit 0)))
  · intro J mem
    exact ⟨(geomActive J (mem_filter.mp mem).1).1,(mem_filter.mp mem).2⟩
  · intro J mem
    obtain ⟨hin,d⟩ := mem_filter.mp mem
    obtain ⟨act,ht⟩ := geomActive J hin
    exact ⟨act,d,ht,rows J (mem_filter.mp hin).1⟩
  · exact disjoint_left.mpr fun _ a b=>(mem_filter.mp a).2 (mem_filter.mp b).2
  · apply K1_14_2_2.fits_mono _ fit
    exact union_subset ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))
  · intro γ hγ zero
    obtain ⟨J,hin,on⟩ := cover γ hγ zero
    by_cases z : sectionDegree J 0=0
    · have mem : J∈noSeeds := mem_filter.mpr ⟨hin,z⟩
      exact Or.inl (joinCovers_covers mem ((seed_spec J mem).2.2 _ _ on))
    · by_cases ord : Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl)
      · have mem : J∈active := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
        by_cases d : dual J
        · exact Or.inr (Or.inr (Or.inr ⟨J,mem_filter.mpr ⟨mem,d⟩,on⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨J,mem_filter.mpr ⟨mem,d⟩,on⟩))
      · have mem : J∈constY := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
        exact Or.inr (Or.inl (mem_biUnion.mpr ⟨J,mem,
          mem_image.mpr ⟨γ,mem_filter.mpr ⟨hγ,on⟩,rfl⟩⟩))
theorem initial_cover {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {G Q₀ : Jet} {plan : Plan} (irr : Irreducible G) (avoid : ¬G∣Q₀)
    (capsG : RowCaps G (plan.primeShape)) (capsQ : RowCaps Q₀ (plan.bank plan.first).shape)
    (zero : ∀ γ∈Γ,jetAt Q₀ (M.label γ) (F.scalar γ)=0) :
    Nonempty (Initial F G Q₀ plan) := by
  obtain ⟨A,geom,fit,rows,cover⟩ := initial_sections irr avoid capsG capsQ (plan.prime_fit)
    (plan.stage_fit plan.first)
  exact classify F geom fit rows (fun γ hγ hG => cover _ _ hG (zero γ hγ))
theorem Initial.rank_ode {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {G Q₀ : Jet} {plan : Plan} (initial : Initial F G Q₀ plan) :
    ∃ E : ODE, ODECaps E (mass initial.rankExit 2) (mass initial.rankExit 1) ∧
      ∀ γ∈Γ,(∃ J∈initial.rankExit,OnMark F J γ) → K1_14_2.fixedAt E (F.scalar γ)=0 := by
  obtain ⟨E,caps,roots⟩ := P1_7_4.rank_equation initial.rankExit initial.rank_geom le_rfl le_rfl
  refine ⟨E,caps,?_⟩
  rintro γ _ ⟨J,hJ,on⟩
  simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on (roots J hJ))

theorem history_from_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {G : Jet} {plan : Plan} (irr : Irreducible G) (capsG : RowCaps G (plan.primeShape))
    (Q : Fin plan.count→Jet) (init : Initial F G (Q plan.first) plan) (avoid : ∀ i,¬G∣Q i)
    (caps : ∀ i,RowCaps (Q i) (plan.bank i).shape)
    (contact : ∀ i γ,γ∈Γ → Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ)))
      (plan.reserve i+1) (Q i)) :
    ∃ kept : ℕ→Finset (Ideal Ambient),
      kept 0=init.parents ∧ kept 1=init.parents ∧ Antitone kept ∧
      (∀ i : Fin plan.count,∀ n,i.val<n → ∀ J∈kept n,Native J (plan.reserve i+1) (Q i)) ∧
      (∀ i : Fin plan.count,∀ n,i.val<n → ∀ c : Fin 4,
        (plan.reserve i+1)*mass (kept n) c≤pairCap (plan.primeShape) (plan.bank i).shape c) ∧
      ∀ i : Fin plan.count,∀ J∈kept i.val,J∉kept (i.val+1) →
        ∃ C : Jet,RowCaps C (plan.bank i).shape ∧ toJet C∉J ∧
          ∀ γ∈Γ,jetAt C (M.label γ) (F.scalar γ)=0 := by
  have on (J : Ideal Ambient) (mem : J∈init.parents) : Active J ∧ dual J ∧ toJet G∈J :=
    let h := init.parent_geom J mem
    ⟨h.1,h.2.1,h.2.2.2.1⟩
  choose S sub pass bound cut using fun i =>
    ExceptionalStage.filter irr (avoid i) capsG (caps i) plan.prime_fit
      (plan.stage_fit i) init.parents on (plan.reserve i) (plan.reserve_small i)
  let selected (i : Fin plan.count) := if i = plan.first then init.parents else S i
  have first : selected plan.first=init.parents := by simp [selected]
  have rzero : plan.reserve plan.first=0 := plan.reserve_zero
  have contact_zero (J : Ideal Ambient) (mem : J∈init.parents) : Native J (plan.reserve plan.first+1) (Q plan.first) := by
    intro w hw
    have hz : w.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp hz]
    exact (init.parent_geom J mem).2.2.2.2
  have sel_pass (i : Fin plan.count) (J : Ideal Ambient) (mem : J∈selected i) :
      Native J (plan.reserve i+1) (Q i) := by
    by_cases zi : i = plan.first
    · subst i; exact contact_zero J (first ▸ mem)
    · exact pass i J (by simpa only [selected,ite_eq_right zi] using mem)
  have sel_bound (i : Fin plan.count) (c : Fin 4) :
      (plan.reserve i+1)*mass (selected i) c≤pairCap (plan.primeShape) (plan.bank i).shape c := by
    by_cases zi : i = plan.first
    · subst i
      rw [rzero, Nat.zero_add, first, one_mul]
      exact K1_14_2_2.mass_mono (subset_union_right (s₁:=init.rankExit) (s₂:=init.parents)) c
        |>.trans (init.fits c)
    · simpa only [selected,ite_eq_right zi] using bound i c
  let kept (n : ℕ) := init.parents.filter (fun J=>∀ i : Fin plan.count,i.val<n → J∈selected i)
  have spec {J n} : J∈kept n ↔ J∈init.parents ∧ ∀ i : Fin plan.count,i.val<n → J∈selected i := mem_filter
  refine ⟨kept,?_,?_,?_,?_,?_,?_⟩
  · ext J; simp [kept]
  · ext J
    refine ⟨fun h=>(spec.mp h).1,fun h=>spec.mpr ⟨h,?_⟩⟩
    intro i hi
    have zi : i = plan.first := Fin.ext (by change i.val = 0; omega)
    subst i
    exact first.symm ▸ h
  · intro n m h J mem
    exact spec.mpr ⟨(spec.mp mem).1,fun i hi=>(spec.mp mem).2 i (hi.trans_le h)⟩
  · intro i n hi J mem
    exact sel_pass i J ((spec.mp mem).2 i hi)
  · intro i n hi c
    have hsub : kept n⊆selected i := fun _ mem=>(spec.mp mem).2 i hi
    exact (Nat.mul_le_mul_left _ (K1_14_2_2.mass_mono hsub c)).trans (sel_bound i c)
  · intro i J prev lost
    obtain ⟨root,prior⟩ := spec.mp prev
    have fail : J∉selected i := by
      intro pass
      apply lost (spec.mpr ⟨root,?_⟩)
      intro j hj
      by_cases same : j=i
      · exact same ▸ pass
      · apply prior
        have diff : j.val≠i.val := fun h=>same (Fin.ext h)
        omega
    have nz : i ≠ plan.first := by
      intro z
      subst i
      exact fail (first.symm ▸ root)
    obtain ⟨C,cap,proper,zero⟩ := cut i J root (by simpa only [selected,ite_eq_right nz] using fail)
    exact ⟨C,cap,proper,fun γ hγ=>zero _ _ (contact i γ hγ)⟩

structure Run {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) (G : Jet) (plan : Plan) where
  row : Fin plan.count → Jet
  row_mem : ∀ i, row i ∈ evaluated Crt (word M) (plan.bank i).shape (plan.cutoff M.overhead.toNat i)
  avoids : ∀ i, ¬ G ∣ row i
  initial : Initial F G (row plan.first) plan
  kept : ℕ → Finset (Ideal Ambient)
  start : kept 0 = initial.parents
  intro_pass : kept 1 = initial.parents
  antitone : Antitone kept
  passed : ∀ (i : Fin plan.count) n, i.val < n → ∀ J ∈ kept n, Native J (plan.reserve i+1) (row i)
  cap : ∀ (i : Fin plan.count) n, i.val < n → ∀ k : Fin 4,
    (plan.reserve i+1)*mass (kept n) k ≤ pairCap plan.primeShape (plan.bank i).shape k
  cut : ∀ (i : Fin plan.count), ∀ J ∈ kept i.val, J ∉ kept (i.val+1) →
    ∃ C : Jet, RowCaps C (plan.bank i).shape ∧ toJet C ∉ J ∧
      ∀ γ∈Γ, jetAt C (M.label γ) (F.scalar γ) = 0

theorem prepare {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) (plan : Plan)
    (ready : plan.Ready M.overhead.toNat)
    (noPole : ∀ j i,(D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (irr : Irreducible G)
    (slope : 0 < G.natDegree) (seeded : UsesSeed G) (capsG : RowCaps G plan.primeShape)
    (degree : plan.degree ≤ jetDegree G) (slopeFloor : plan.slopeFloor ≤ G.natDegree)
    (physicalFloor : plan.physicalFloor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) (seedFloor : plan.seedFloor ≤ seedDegree G) :
    Nonempty (Run F Crt G plan) := by
  choose Q inside avoid using ready.avoid Crt (word M) phys irr slope seeded degree
    slopeFloor physicalFloor seedFloor
  have caps (i : Fin plan.count) : RowCaps (Q i) (plan.bank i).shape :=
    evaluated_shape Crt (word M) (inside i)
  have contact (i : Fin plan.count) (γ : K) (hγ : γ∈Γ) :
      Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (plan.reserve i+1) (Q i) :=
    contact_at_mark F Crt noPole residues (inside i)
      (FreeSource.buffered_fit (plan.bank i) 179720 _ (plan.reserve i) (ready.wide i)) γ hγ
  obtain ⟨ini⟩ := initial_cover F irr (avoid plan.first) capsG (caps plan.first)
    (fun γ hγ => zero_of_contact (contact plan.first γ hγ))
  obtain ⟨kept, start, intro_pass, anti, passed, cap, cut⟩ :=
    history_from_initial irr capsG Q ini avoid caps contact
  exact ⟨⟨Q, inside, avoid, ini, kept, start, intro_pass, anti, passed, cap, cut⟩⟩

theorem Run.parent_geom {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {plan : Plan} (R : Run F Crt G plan)
    {n : ℕ} {J : Ideal Ambient} (mem : J∈R.kept n) :
    Active J ∧ dual J ∧ J.height=2 ∧ toJet G∈J ∧ toJet (R.row plan.first)∈J :=
  R.initial.parent_geom J (R.start ▸ R.antitone (Nat.zero_le n) mem)


end
end Lower6960.EarlyJoinBridgeRescue
end Z6969Source0614

section Z6969Source0615
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

namespace Lower6960.EarlyJoinBridgeRescue
noncomputable section

open Finset
open K1 (K)
open K1_14 (Shape Jet jetAt atX)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (CutCover RowCaps Active emptyCut joinCuts joinCuts_cost mass mass_mono
  weight dot sectionDegree sum_dot)
open K1_14_2_2_4 (pairCap)
open K1_14_3 (Surface Parent)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open P1_7_4 (Mass massQ massQ_mono dotQ weightedBill bill_bound_with_final)
open Mid6971RescueGeometry (Model Family OnMark OnSurface proper_cut beforeCuts)
open scoped BigOperators Classical

def Plan.cutShape (plan : Plan) (i : ℕ) : Shape :=
  if hi : i + 1 < plan.count then (plan.bank ⟨i + 1, hi⟩).shape else ⟨0, 0, 0, 0⟩

def Plan.history (plan : Plan) : ℕ → Mass
  | 0 => fun k => plan.initialCap k
  | i + 1 =>
    if hi : i + 1 < plan.count then
      let j : Fin plan.count := ⟨i + 1, hi⟩
      fun k => min (plan.history i k)
        ((pairCap plan.primeShape (plan.bank j).shape k : ℚ) / (plan.reserve j + 1 : ℕ))
    else plan.history i

section Run

variable {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
variable {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {plan : Plan}
variable (R : Run F Crt G plan)

/-- Stage zero introduces the parent set, so the cut list starts at stage one. -/
def Run.live (i : ℕ) : Finset (Ideal Ambient) := R.kept (i + 1)

def Run.lost (i : ℕ) : Finset (Ideal Ambient) := R.live i \ R.live (i + 1)

theorem Run.live_start : R.live 0 = R.initial.parents := R.intro_pass

theorem Run.next_sub (i : ℕ) : R.live (i + 1) ⊆ R.live i :=
  R.antitone (Nat.le_succ (i + 1))

theorem Run.live_mass (i : ℕ) (hi : i < plan.count) (k : Fin 4) :
    massQ (R.live i) k ≤ plan.history i k := by
  induction i with
  | zero =>
    rw [R.live_start]
    exact (Nat.cast_le (α := ℚ)).mpr
      ((mass_mono (subset_union_right : R.initial.parents ⊆ R.initial.rankExit ∪ R.initial.parents)
        k).trans (R.initial.fits k))
  | succ i ih =>
    rw [Plan.history, dite_eq_left hi]
    apply le_min
    · exact (massQ_mono (R.next_sub i) k).trans (ih (by omega))
    · let j : Fin plan.count := ⟨i + 1, hi⟩
      have hcap := R.cap j (i + 1 + 1) (by change i+1 < i+1+1; omega) k
      apply (le_div_iff₀ (by positivity : (0 : ℚ) < ((plan.reserve j + 1 : ℕ) : ℚ))).mpr
      have h : mass (R.live (i + 1)) k * (plan.reserve j + 1) ≤
          pairCap plan.primeShape (plan.bank j).shape k := by
        simpa only [Run.live, Nat.mul_comm] using hcap
      change (mass (R.live (i + 1)) k : ℚ) * ((plan.reserve j + 1 : ℕ) : ℚ) ≤
        (pairCap plan.primeShape (plan.bank j).shape k : ℚ)
      exact_mod_cast h

theorem Run.cut_cover {i : ℕ} (hi : i + 1 < plan.count) :
    ∃ C : CutCover,
      (∀ fee, C.cost fee ≤ dot (weight (plan.cutShape i) fee) (mass (R.lost i))) ∧
      ∀ γ∈Γ, (∃ J∈R.lost i, OnMark F J γ) →
        γ ∈ C.direct ∨ ∃ Q∈C.curves, OnMark F Q γ := by
  let j : Fin plan.count := ⟨i + 1, hi⟩
  have shape : plan.cutShape i = (plan.bank j).shape := by
    rw [Plan.cutShape, dite_eq_left hi]
  have oneCut (J : Ideal Ambient) (mem : J∈R.lost i) :
      ∃ C : CutCover, (∀ fee, C.cost fee ≤
        dot (weight (plan.cutShape i) fee) (sectionDegree J)) ∧
        ∀ γ∈Γ, OnMark F J γ → γ∈C.direct ∨ ∃ Q∈C.curves, OnMark F Q γ := by
    obtain ⟨present, absent⟩ := mem_sdiff.mp mem
    obtain ⟨P, caps, proper, roots⟩ := R.cut j J present absent
    rw [shape]
    exact proper_cut F _ (plan.stage_fit j) (R.parent_geom present).1 caps proper roots
  let C (J : Ideal Ambient) : CutCover :=
    if mem : J∈R.lost i then Classical.choose (oneCut J mem) else emptyCut
  have spec (J : Ideal Ambient) (mem : J∈R.lost i) :
      (∀ fee, (C J).cost fee ≤ dot (weight (plan.cutShape i) fee) (sectionDegree J)) ∧
        ∀ γ∈Γ, OnMark F J γ → γ∈(C J).direct ∨ ∃ Q∈(C J).curves, OnMark F Q γ := by
    simpa only [C, dite_eq_left mem] using Classical.choose_spec (oneCut J mem)
  refine ⟨joinCuts (R.lost i) C, ?_, ?_⟩
  · intro fee
    exact (joinCuts_cost _ _ _).trans
      ((sum_le_sum fun J mem => (spec J mem).1 fee).trans_eq (sum_dot _ _))
  · rintro γ hγ ⟨J, mem, on⟩
    rcases (spec J mem).2 γ hγ on with point | ⟨Q, hQ, hmark⟩
    · exact Or.inl (mem_biUnion.mpr ⟨J, mem, point⟩)
    · exact Or.inr ⟨Q, mem_biUnion.mpr ⟨J, mem, hQ⟩, hmark⟩

theorem Run.retained_or_lost (stop : ℕ) {J : Ideal Ambient} (mem : J∈R.initial.parents) :
    J∈R.live stop ∨ ∃ i < stop, J∈R.lost i := by
  by_cases h : ∃ i < stop, J∈R.lost i
  · exact Or.inr h
  · left
    have live : ∀ n ≤ stop, J∈R.live n := by
      intro n hn
      induction n with
      | zero => exact R.live_start.symm ▸ mem
      | succ n ih =>
        by_contra absent
        exact h ⟨n, by omega, mem_sdiff.mpr ⟨ih (by omega), absent⟩⟩
    exact live stop le_rfl

private def Run.jointLive : ℕ → Finset (Ideal Ambient)
  | 0 => R.initial.rankExit ∪ R.initial.parents
  | i + 1 => R.live i

private def Run.jointLost : ℕ → Finset (Ideal Ambient)
  | 0 => R.initial.rankExit
  | i + 1 => R.lost i

/-- Stopping before terminal interpolation keeps the complete final credit. -/
theorem Run.early_bill (stop : ℕ) (stop_ok : stop < plan.count) (rank : Mass) (cut : ℕ → Mass) :
    dotQ rank (massQ R.initial.rankExit) + (∑ i∈range stop, dotQ (cut i) (massQ (R.lost i))) +
      dotQ (P1_7_4.running (beforeCuts rank cut) (stop + 1)) (massQ (R.live stop)) ≤
      weightedBill (stop + 1) (beforeCuts rank cut)
        (beforeCuts (fun k => plan.initialCap k) plan.history) := by
  have bill := bill_bound_with_final (stop + 1) (beforeCuts rank cut)
    (beforeCuts (fun k => plan.initialCap k) plan.history) R.jointLive R.jointLost ?_ ?_ ?_
  · rw [sum_range_succ'] at bill
    simpa only [beforeCuts, Run.jointLost, Run.jointLive, add_comm] using bill
  · intro i hi
    cases i with
    | zero => simpa only [Run.jointLive, R.live_start] using
        (subset_union_right : R.initial.parents ⊆ R.initial.rankExit ∪ R.initial.parents)
    | succ i => exact R.next_sub i
  · intro i hi
    cases i with
    | zero =>
      intro J mem
      apply mem_sdiff.mpr
      refine ⟨mem_union_left _ mem, ?_⟩
      rw [Run.jointLive, R.live_start]
      exact fun h => (disjoint_left.mp R.initial.disjoint) mem h
    | succ i => exact subset_rfl
  · intro i hi k
    cases i with
    | zero => exact (Nat.cast_le (α := ℚ)).mpr (R.initial.fits k)
    | succ i => exact R.live_mass i (by omega) k

theorem Run.stop_surfaces (stop : ℕ) :
    ∃ S : Finset Surface,
      (∀ q∈S, Parent q ∧ ∃ J∈R.live stop, q.asIdeal = J.comap toJet) ∧
      ∀ γ∈Γ, (∃ J∈R.live stop, OnMark F J γ) → ∃ q∈S, OnSurface F q γ := by
  let getGeom (J : R.live stop) := R.parent_geom J.property
  let surface (J : R.live stop) := surfaceOf J.val (getGeom J).1.prime
  let S := (R.live stop).attach.image surface
  refine ⟨S, ?_, ?_⟩
  · intro q hq
    obtain ⟨J, _, rfl⟩ := mem_image.mp hq
    have hJ := getGeom J
    exact ⟨parent_of_dual hJ.1 hJ.2.2.1 hJ.2.1, J.val, J.property, rfl⟩
  · rintro γ _ ⟨J, hJ, on⟩
    let q : R.live stop := ⟨J, hJ⟩
    refine ⟨surface q, mem_image.mpr ⟨q, mem_attach _ _, rfl⟩, ?_⟩
    intro P mem
    rw [← K1_14_2.eval_toJet]
    exact RingHom.mem_ker.mp (on mem)

theorem Run.stop_books (stop : ℕ) (stop_ok : stop < plan.count) :
    ∃ C : ℕ → CutCover,
      (∀ i < stop, ∀ fee, (C i).cost fee ≤
        dot (weight (plan.cutShape i) fee) (mass (R.lost i))) ∧
      ∀ γ∈Γ, jetAt G (M.label γ) (F.scalar γ) = 0 →
        R.initial.seeds.Covers (M.label γ) ∨ atX (F.scalar γ) ∈ R.initial.ordinates ∨
        (∃ J∈R.initial.rankExit, OnMark F J γ) ∨
        (∃ i < stop, γ ∈ (C i).direct ∨ ∃ Q∈(C i).curves, OnMark F Q γ) ∨
        ∃ J∈R.live stop, OnMark F J γ := by
  have pick (i : ℕ) : ∃ C : CutCover, i < stop →
      (∀ fee, C.cost fee ≤ dot (weight (plan.cutShape i) fee) (mass (R.lost i))) ∧
      ∀ γ∈Γ, (∃ J∈R.lost i, OnMark F J γ) →
        γ∈C.direct ∨ ∃ Q∈C.curves, OnMark F Q γ := by
    by_cases hi : i < stop
    · obtain ⟨C, fee, covers⟩ := R.cut_cover (i := i) (by omega)
      exact ⟨C, fun _ => ⟨fee, covers⟩⟩
    · exact ⟨emptyCut, fun h => (hi h).elim⟩
  choose C valid using pick
  refine ⟨C, fun i h => (valid i h).1, ?_⟩
  intro γ hγ hG
  rcases R.initial.covers γ hγ hG with seed | ordinate | rank | ⟨J, parent, marked⟩
  · exact Or.inl seed
  · exact Or.inr (Or.inl ordinate)
  · exact Or.inr (Or.inr (Or.inl rank))
  · rcases R.retained_or_lost stop parent with live | ⟨i, hi, lost⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨J, live, marked⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, (valid i hi).2 γ hγ ⟨J,lost,marked⟩⟩)))

end Run


end
end Lower6960.EarlyJoinBridgeRescue
end Z6969Source0615

section Z6969Source0616
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 30000

namespace Lower6960.EarlyJoinBridgeRescue
noncomputable section

open Checkpoint.MidJoinStockWindow
open Research6966
open Mid6971RescueGeometry (Model Family)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)

def Plan.request (plan : Plan) (i : Fin plan.count) : Request :=
  ⟨plan.bank i, plan.reserve i, plan.degree, plan.slopeFloor, plan.physicalFloor, plan.seedFloor⟩

structure Plan.Sources (plan : Plan) (first last : ℕ) : Prop where
  first_pos : 0 < first
  last_safe : last ≤ 131070
  slope_pos : 0 < plan.slopeFloor
  rank : ∀ i, P3_7_1.BankOK (plan.bank i)
  reserve_fit : ∀ i, 2 * plan.reserve i ≤ (plan.bank i).shape.B
  seed_small : ∀ i, (plan.bank i).shape.U < K1.p
  narrow : ∀ i, (plan.bank i).shape.J < 131071-last
  width : ∀ i, HelperSource.WidthGuard (plan.bank i) 179720 first (plan.reserve i)
  covers : ∀ i, ∃ ends, Cover (Triangular (plan.request i)) last first ends

theorem Plan.Sources.ready {plan : Plan} {first last h : ℕ} (S : plan.Sources first last)
    (lo : first ≤ h) (hi : h ≤ last) : plan.Ready h := by
  refine ⟨S.first_pos.trans_le lo, hi.trans S.last_safe, S.rank, S.seed_small, ?_, ?_⟩
  · intro i
    exact HelperSource.width_at_height (plan.bank i) 179720 first h (plan.reserve i) lo
      (hi.trans (S.last_safe.trans (by decide))) (S.reserve_fit i) (S.width i)
  · intro i
    obtain ⟨ends, cov⟩ := S.covers i
    obtain ⟨left,right,hlo,hhi,high,cert⟩ := covered cov lo hi
    exact triangle_positive (plan.request i) (S.first_pos.trans_le lo) hlo hhi
      ((S.narrow i).trans_le (Nat.sub_le_sub_left high 131071)) S.slope_pos cert

/-- Instantiate the single physical rescue producer from a bank/height receipt. -/
theorem Plan.Sources.run {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    {plan : Plan} {first last : ℕ} (S : plan.Sources first last)
    (lo : first ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ last)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : plan.slopeFloor ≤ G.natDegree) (seeded : UsesSeed G) (caps : RowCaps G plan.primeShape)
    (degree : plan.degree ≤ jetDegree G) (seed : plan.seedFloor ≤ seedDegree G)
    (physical : plan.physicalFloor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) : Nonempty (Run F Crt G plan) :=
  EarlyJoinBridgeRescue.prepare F Crt plan (S.ready lo hi) noPole residues phys prime.irreducible
    (S.slope_pos.trans_le slope) seeded caps degree slope physical seed


end
end Lower6960.EarlyJoinBridgeRescue
end Z6969Source0616

section Z6969Source0617
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

namespace Lower6960.EarlyJoinBridgeRescue
noncomputable section

open Finset Polynomial
open K1 (K)
open K1_14 (Jet Shape atX jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (CutCover emptyCut joinCuts joinCuts_cost mass mass_mono weight dot
  sectionDegree sum_dot)
open K1_14_3 (Surface Parent)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open P1_7_4 (Mass massQ massQ_mono dotQ weightedBill bill_bound bill_bound_with_final)
open Mid6971RescueGeometry (Model Family OnMark OnSurface word contact_at_mark zero_of_contact
  proper_cut beforeCuts)
open EarlyJoinBridgeMain (terminalShape TerminalPass SurfacePass terminal_failure)
open scoped BigOperators Classical

variable {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
variable {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {plan : Plan}

structure Book (R : Run F Crt G plan) where
  steps : ℕ
  live : ℕ → Finset (Ideal Ambient)
  shape : ℕ → Shape
  capacity : ℕ → Mass
  start : live 0 = R.initial.parents
  next : ∀ i < steps, live (i + 1) ⊆ live i
  bound : ∀ i < steps, ∀ k, massQ (live i) k ≤ capacity i k
  initial_bound : ∀ i < steps, ∀ k, massQ (live i) k ≤ (plan.initialCap k : ℚ)
  cut : ℕ → CutCover
  cut_cost : ∀ i < steps, ∀ fee,
    (cut i).cost fee ≤ dot (weight (shape i) fee) (mass (live i \ live (i + 1)))
  cut_cover : ∀ i < steps, ∀ γ ∈ Γ,
    (∃ J ∈ live i \ live (i + 1), OnMark F J γ) →
    γ ∈ (cut i).direct ∨ ∃ J ∈ (cut i).curves, OnMark F J γ

variable (R : Run F Crt G plan)

def Book.lost {R : Run F Crt G plan} (B : Book R) (i : ℕ) := B.live i \ B.live (i + 1)
def Book.final {R : Run F Crt G plan} (B : Book R) := B.live B.steps

theorem Book.early (stop : ℕ) (fits : stop < plan.count) :
    ∃ B : Book R, B.steps = stop ∧ B.final = R.live stop ∧
      B.shape = plan.cutShape ∧ B.capacity = plan.history := by
  have pick (i : ℕ) : ∃ C : CutCover, i < stop →
      (∀ fee, C.cost fee ≤ dot (weight (plan.cutShape i) fee) (mass (R.lost i))) ∧
      ∀ γ∈Γ, (∃ J∈R.lost i, OnMark F J γ) →
        γ∈C.direct ∨ ∃ J∈C.curves, OnMark F J γ := by
    by_cases hi : i < stop
    · obtain ⟨C, cost, cover⟩ := R.cut_cover (i := i) (by omega)
      exact ⟨C, fun _ => ⟨cost, cover⟩⟩
    · exact ⟨emptyCut, fun h => (hi h).elim⟩
  choose C valid using pick
  have initialCap (i : ℕ) (k : Fin 4) :
      massQ (R.live i) k ≤ (plan.initialCap k : ℚ) := by
    have sub : R.live i ⊆ R.initial.rankExit ∪ R.initial.parents := by
      rw [← R.start]
      exact (R.antitone (Nat.zero_le _)).trans subset_union_right
    exact (Nat.cast_le (α := ℚ)).mpr ((mass_mono sub k).trans (R.initial.fits k))
  exact ⟨⟨stop, R.live, plan.cutShape, plan.history, R.live_start, fun i _ => R.next_sub i,
    fun i hi k => R.live_mass i (hi.trans fits) k, fun i _ k => initialCap i k, C,
    fun i h => (valid i h).1, fun i h => (valid i h).2⟩, rfl, rfl, rfl, rfl⟩

def Run.terminal (R : Run F Crt G plan) : Finset (Ideal Ambient) :=
  (R.live (plan.count - 1)).filter (TerminalPass Crt (word M))

private theorem Run.terminal_cut
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ C : CutCover,
      (∀ fee, C.cost fee ≤ dot (weight terminalShape fee) (mass (R.live (plan.count - 1) \ R.terminal))) ∧
      ∀ γ∈Γ, (∃ J ∈ R.live (plan.count - 1) \ R.terminal, OnMark F J γ) →
        γ∈C.direct ∨ ∃ J∈C.curves, OnMark F J γ := by
  let lost := R.live (plan.count - 1) \ R.terminal
  have oneCut (J : Ideal Ambient) (mem : J∈lost) :
      ∃ C : CutCover, (∀ fee, C.cost fee ≤ dot (weight terminalShape fee) (sectionDegree J)) ∧
        ∀ γ∈Γ, OnMark F J γ → γ∈C.direct ∨ ∃ Q∈C.curves, OnMark F Q γ := by
    obtain ⟨present, absent⟩ := mem_sdiff.mp mem
    have hfail : ¬ TerminalPass Crt (word M) J :=
      fun pass => absent (mem_filter.mpr ⟨present, pass⟩)
    obtain ⟨s, P, multiplicity, inside, cap, avoids⟩ := terminal_failure Crt (word M) hfail
    have zero (γ : K) (hit : γ ∈ Γ) : jetAt P (M.label γ) (F.scalar γ) = 0 := by
      apply zero_of_contact (r := 0)
      have fit : s.m*179720-1+2*M.overhead.toNat*0 < s.m*179720 := by
        rw [Nat.mul_zero,Nat.add_zero]
        exact Nat.sub_lt (Nat.mul_pos multiplicity (by decide)) (by decide)
      exact contact_at_mark F Crt noPole residues (s:=s) (W:=s.m*179720-1) (r:=0) (P:=P) inside fit γ hit
    exact proper_cut F _ (by decide) (R.parent_geom present).1 cap avoids zero
  let C (J : Ideal Ambient) : CutCover :=
    if mem : J∈lost then Classical.choose (oneCut J mem) else emptyCut
  have spec (J : Ideal Ambient) (mem : J∈lost) :
      (∀ fee, (C J).cost fee ≤ dot (weight terminalShape fee) (sectionDegree J)) ∧
        ∀ γ∈Γ, OnMark F J γ → γ∈(C J).direct ∨ ∃ Q∈(C J).curves, OnMark F Q γ := by
    simpa only [C, dite_eq_left mem] using Classical.choose_spec (oneCut J mem)
  refine ⟨joinCuts lost C, ?_, ?_⟩
  · intro fee
    exact (joinCuts_cost _ _ _).trans
      ((sum_le_sum fun J mem => (spec J mem).1 fee).trans_eq (sum_dot _ _))
  · rintro γ hγ ⟨J, mem, on⟩
    rcases (spec J mem).2 γ hγ on with point | ⟨Q, hQ, hmark⟩
    · exact Or.inl (mem_biUnion.mpr ⟨J, mem, point⟩)
    · exact Or.inr ⟨Q, mem_biUnion.mpr ⟨J, mem, hQ⟩, hmark⟩

def Plan.normalShape (plan : Plan) (i : ℕ) : Shape :=
  if i + 1 < plan.count then plan.cutShape i else terminalShape

/-- The final cut is the actual terminal-bank test, with its own envelope. -/
theorem Book.normal
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ B : Book R, B.steps = plan.count ∧ B.final = R.terminal ∧
      B.shape = plan.normalShape ∧ B.capacity = plan.history := by
  obtain ⟨Cₜ, cₜ, hₜ⟩ := R.terminal_cut noPole residues
  let live (i : ℕ) := if i < plan.count then R.live i else R.terminal
  let shape := plan.normalShape
  have step (i : ℕ) (hi : i < plan.count) : live (i + 1) ⊆ live i := by
    by_cases next : i + 1 < plan.count
    · simpa only [live, ite_eq_left hi, ite_eq_left next] using R.next_sub i
    · have eq : i = plan.count - 1 := by omega
      have old : live i = R.live (plan.count - 1) := by rw [show live i = R.live i from if_pos hi, eq]
      have new : live (i + 1) = R.terminal := by simp only [live, ite_eq_right next]
      rw [old, new]
      exact filter_subset _ _
  have pick (i : ℕ) : ∃ C : CutCover, i < plan.count →
      (∀ fee, C.cost fee ≤ dot (weight (shape i) fee) (mass (live i \ live (i+1)))) ∧
      ∀ γ∈Γ, (∃ J ∈ live i \ live (i+1), OnMark F J γ) →
        γ∈C.direct ∨ ∃ J∈C.curves, OnMark F J γ := by
    by_cases hn : i < plan.count
    · by_cases next : i+1 < plan.count
      · obtain ⟨C, c, hC⟩ := R.cut_cover next
        exact ⟨C, fun _ => by simpa only [shape, Plan.normalShape, live, ite_eq_left hn, ite_eq_left next,
          Run.lost] using And.intro c hC⟩
      · have eq : i = plan.count - 1 := by omega
        have old : live i = R.live (plan.count - 1) := by rw [show live i = R.live i from if_pos hn, eq]
        have new : live (i + 1) = R.terminal := by simp only [live, ite_eq_right next]
        have last : shape i = terminalShape := by simp only [shape, Plan.normalShape, ite_eq_right next]
        exact ⟨Cₜ, fun _ => by simpa only [last, old, new] using And.intro cₜ hₜ⟩
    · exact ⟨emptyCut, fun h => (hn h).elim⟩
  choose C valid using pick
  have initialCap (i : ℕ) (hi : i < plan.count) (k : Fin 4) :
      massQ (live i) k ≤ (plan.initialCap k : ℚ) := by
    simp only [live, ite_eq_left hi]
    have sub : R.live i ⊆ R.initial.rankExit ∪ R.initial.parents := by
      rw [← R.start]
      exact (R.antitone (Nat.zero_le _)).trans subset_union_right
    exact (Nat.cast_le (α := ℚ)).mpr ((mass_mono sub k).trans (R.initial.fits k))
  refine ⟨⟨plan.count, live, shape, plan.history, ?_, step,
    fun i hi k => by simpa only [live, ite_eq_left hi] using R.live_mass i hi k,
    initialCap, C, fun i h => (valid i h).1, fun i h => (valid i h).2⟩, rfl, ?_, rfl, rfl⟩
  · simpa only [live, ite_eq_left plan.positive] using R.live_start
  · change live plan.count = R.terminal
    simp only [live, Nat.lt_irrefl, ite_false]

variable {R} (B : Book R)

theorem Book.retained_or_lost {J : Ideal Ambient} (mem : J∈R.initial.parents) :
    J∈B.final ∨ ∃ i < B.steps, J∈B.lost i := by
  by_cases h : ∃ i < B.steps, J∈B.lost i
  · exact Or.inr h
  · left
    have live : ∀ n ≤ B.steps, J∈B.live n := by
      intro n hn
      induction n with
      | zero => exact B.start.symm ▸ mem
      | succ n ih =>
        by_contra absent
        exact h ⟨n, by omega, mem_sdiff.mpr ⟨ih (by omega), absent⟩⟩
    exact live B.steps le_rfl

theorem Book.cut_marks {γ : K} (hγ : γ ∈ Γ)
    (roots : jetAt G (M.label γ) (F.scalar γ) = 0) :
    R.initial.seeds.Covers (M.label γ) ∨ atX (F.scalar γ) ∈ R.initial.ordinates ∨
    (∃ J∈R.initial.rankExit, OnMark F J γ) ∨
    (∃ i < B.steps, γ ∈ (B.cut i).direct ∨ ∃ Q∈(B.cut i).curves, OnMark F Q γ) ∨
    ∃ J∈B.final, OnMark F J γ := by
  rcases R.initial.covers γ hγ roots with seed | ordinate | rank | ⟨J, parent, marked⟩
  · exact Or.inl seed
  · exact Or.inr (Or.inl ordinate)
  · exact Or.inr (Or.inr (Or.inl rank))
  · rcases B.retained_or_lost parent with live | ⟨i, hi, lost⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨J, live, marked⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, B.cut_cover i hi γ hγ ⟨J,lost,marked⟩⟩)))

private def Book.jointLive : ℕ → Finset (Ideal Ambient)
  | 0 => R.initial.rankExit ∪ R.initial.parents
  | i + 1 => B.live i

private def Book.jointLost : ℕ → Finset (Ideal Ambient)
  | 0 => R.initial.rankExit
  | i + 1 => B.lost i

theorem Book.joint_bill (rank : Mass) (cut : ℕ → Mass) :
    dotQ rank (massQ R.initial.rankExit) +
      (∑ i∈range B.steps, dotQ (cut i) (massQ (B.lost i))) +
      dotQ (P1_7_4.running (beforeCuts rank cut) (B.steps + 1)) (massQ B.final) ≤
      weightedBill (B.steps + 1) (beforeCuts rank cut)
        (beforeCuts (fun k => plan.initialCap k) B.capacity) := by
  have bill := bill_bound_with_final (B.steps + 1) (beforeCuts rank cut)
    (beforeCuts (fun k => plan.initialCap k) B.capacity) B.jointLive B.jointLost ?_ ?_ ?_
  · rw [sum_range_succ'] at bill
    simp only [beforeCuts, Book.jointLost, Book.jointLive, Book.final] at bill ⊢
    linarith only [bill]
  · intro i hi
    cases i with
    | zero => simpa only [Book.jointLive, B.start] using
        (subset_union_right : R.initial.parents ⊆ R.initial.rankExit ∪ R.initial.parents)
    | succ i => exact B.next i (by omega)
  · intro i hi
    cases i with
    | zero =>
      intro J mem
      apply mem_sdiff.mpr
      refine ⟨mem_union_left _ mem, ?_⟩
      rw [Book.jointLive, B.start]
      exact fun h => (disjoint_left.mp R.initial.disjoint) mem h
    | succ i => exact subset_rfl
  · intro i hi k
    cases i with
    | zero => exact (Nat.cast_le (α := ℚ)).mpr (R.initial.fits k)
    | succ i => exact B.bound i (by omega) k

end


end Lower6960.EarlyJoinBridgeRescue
end Z6969Source0617

end Merged_CP_EarlyJoinBridgeRescueBase
