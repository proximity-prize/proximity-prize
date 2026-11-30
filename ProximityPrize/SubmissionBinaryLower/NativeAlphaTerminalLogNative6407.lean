import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalHighDegrees6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrors6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalSums6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalNormalized6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

private theorem nz (f : K[X]) (h : f≠0) : planeMap f≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

noncomputable def terminalLogErrA (data : A.TerminalData B r) : E :=
  planeMap B.den*((planeMap (C A.gamma))^2*planeMap (D.gj 2))*
    (A.terminalZ B)^2*data.S/((A.terminalV B)^2*A.terminalY B)

noncomputable def terminalLogErrB (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : E :=
  planeMap (A.secondG B)*planeMap A.layer.den/(A.terminalCross B)

noncomputable def terminalLogSigma (data : A.TerminalData B r) (x : L) : ℤ :=
  3*ord x (ext A.terminalK)-2*ord x (ext (A.terminalD B))-ord x (ext data.S)-
    ord x (ext (A.terminalY B))

noncomputable def terminalLogTarget (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r : K[X]) (bonus : L→ℤ) (x : L) : ℤ :=
  ord x (ext (planeMap (A.secondG B)))+bonus x-3*ord x (ext (A.terminalD B))-
    (ord x (ext A.terminalK)-ord x (ext (terminalCost s p q r)))

structure TerminalLogPlaceRows (data : A.TerminalData B r) (bonus : L→ℤ) : Prop where
  near : ∀ x : L, 0<ord x (ext (planeMap (A.secondG B))) →
    0<terminalLogTarget A B r bonus x →
    terminalLogTarget A B r bonus x≤
      min (ord x (ext (terminalLogErrA data))) (ord x (ext (terminalLogErrB A B)))
  away : ∀ x : L, ord x (ext (planeMap (A.secondG B)))=0 →
    terminalLogTarget A B r bonus x+|terminalLogSigma data x|≤0

noncomputable def terminalNormalizedV (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (e : K[X]) (C₄ : EL) : EL :=
  (ext (planeMap e))^(2^(j-2))*(ext (A.terminalD B)*ext (A.terminalV B))/C₄

theorem native_terminal_log_lift (data : A.TerminalData B r)
    (p0 : s.P0≠0) (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (j : ℕ) (level : 5≤j) (J e : K[X]) (Jn : J≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j))
    (C₄ : EL) (cPow : C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
    (bonus : L→ℤ) (localRows : TerminalLogPlaceRows data bonus)
    (markers : Finset L) (bonus_zero : ∀ x∉markers,bonus x=0)
    (b : ℤ) (total : b≤∑ x∈markers,bonus x)
    (positive : 0<7*spatialDegree (planeMap (A.secondG B))-24*spatialDegree (A.terminalD B)-
      8*spatialDegree A.terminalK+8*spatialDegree (terminalCost s p q r)+8*b) :
    ∃ root : EL,terminalNormalizedV A B j e C₄=root^(2^(j-4)) := by
  let u := terminalNormalizedV A B j e C₄
  by_cases atOne : u+1=0
  · refine ⟨1,?_⟩
    rw [one_pow]
    exact (eq_neg_of_add_eq_zero_left atOne).trans (CharTwo.neg_eq _)
  let g := ext (planeMap (A.secondG B))
  let d := ext (A.terminalD B)
  let k := ext A.terminalK
  let cost := ext (terminalCost s p q r)
  let v := ext (A.terminalV B)
  let f := ext data.S
  let y := ext (A.terminalY B)
  let zd := ext (planeMap B.den)
  let z := (ext (planeMap e))^(2^(j-2))
  have nz₀ (w : E) (h : w≠0) : ext w≠0 := (_root_.map_ne_zero ext).mpr h
  have Dn : d≠0 := nz₀ _ data.den_ne
  have Vn : v≠0 := nz₀ _ data.terminalV_ne
  have Sn : f≠0 := nz₀ _ data.S_ne
  have Yn : y≠0 := nz₀ _ (A.terminalY_ne B)
  have En : e≠0 := fun z => B.den_ne (by rw [dPow,z,zero_pow (by positivity)])
  have zn : z≠0 := pow_ne_zero _ (nz₀ _ (nz _ En))
  have cn : C₄≠0 := fun z => mul_ne_zero (mul_ne_zero Vn Sn) Yn
    (by rw [←cPow,z,zero_pow (by decide)])
  have pw : (2:ℕ)^(j-2)*4=2^j := by
    rw [←show (2:ℕ)^2=4 by decide,←pow_add,Nat.sub_add_cancel ((by decide : 2≤5).trans level)]
  have zEq : z^4=zd := by
    unfold z zd
    rw [←pow_mul,pw,dPow,map_pow,map_pow]
  have id : (u+1)^4=ext (terminalLogErrA data)+ext (terminalLogErrB A B) := by
    have clearance : d=ext B.next*ext (A.terminalCross B) := by
      unfold d NativeAlphaData.terminalD
      rw [map_mul]
    have core := congrArg ext data.fourth_error_identity
    simp only [map_mul,map_add,map_pow] at core
    have val := terminal_normalized_fourth d v f y zd z
      (ext ((planeMap (C A.gamma))^2*planeMap (D.gj 2))) (ext (A.terminalZ B))
      g (ext (planeMap A.layer.den)) (ext B.next) (ext (A.terminalCross B)) C₄
      Vn Sn Yn (nz₀ _ B.next_ne) (nz₀ _ data.terminalCross_ne) zEq cPow clearance
      (by simpa only [v,f,y,zd,d,g,NativeAlphaData.TerminalData.fourthErrA,
          NativeAlphaData.TerminalData.fourthErrB,map_mul,map_pow,map_div₀] using core)
    simpa only [u,terminalNormalizedV,z,d,v,f,y,zd,g,terminalLogErrA,terminalLogErrB,
      map_mul,map_pow,map_div₀] using val
  have gLo (x : L) : 0≤ord x g := by
    change 0≤ord x (ext (planeMap (A.secondG B)))
    rw [extended_polynomial_order]
    positivity
  have gd (x : L) : ((2^j:ℕ):ℤ)∣ord x g := by
    change ((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B)))
    rw [gPow,map_pow,map_pow,ord_pow x (nz₀ _ (nz _ Jn))]
    exact dvd_mul_right _ _
  have zdDiv (x : L) : ((2^j:ℕ):ℤ)∣ord x zd := by
    change ((2^j:ℕ):ℤ)∣ord x (ext (planeMap B.den))
    rw [dPow,map_pow,map_pow,ord_pow x (nz₀ _ (nz _ En))]
    exact dvd_mul_right _ _
  have uOrder (x : L) : 4*ord x u=ord x zd+terminalLogSigma data x := by
    have eq := terminal_normalized_order x d v f y zd z C₄ Dn Vn Sn Yn zn cn zEq cPow
    have Vord : ord x v=ord x k-2*ord x d := by
      unfold v NativeAlphaData.terminalV
      rw [map_div₀,map_pow,ord_div x (nz₀ _ data.root_ne) (pow_ne_zero 2 Dn),ord_pow x Dn] <;> rfl
    change 4*ord x u=ord x zd+(3*ord x k-2*ord x d-ord x f-ord x y)
    change 4*ord x u=_ at eq
    linarith only [eq,Vord]
  have aN : terminalLogErrA data≠0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ B.den_ne)
      (mul_ne_zero (pow_ne_zero _ (nz _ (C_ne_zero.mpr A.gamma_ne))) (nz _ D.g2_ne_zero)))
      (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
      (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.terminalY_ne B))
  have bN : terminalLogErrB A B≠0 :=
    div_ne_zero (mul_ne_zero (nz _ data.secondG_ne) (nz _ A.layer.den_ne)) data.terminalCross_ne
  have n : ext (terminalLogErrA data)+ext (terminalLogErrB A B)≠0 :=
    fun zero => pow_ne_zero 4 atOne (id.trans zero)
  have near (x : L) (h : 0<ord x g) (t : 0<ord x g+bonus x-3*ord x d-(ord x k-ord x cost)) :
      ord x g+bonus x-3*ord x d-(ord x k-ord x cost)≤4*ord x (u+1) := by
    have b := (localRows.near x h t).trans (min_le_ord_add x (nz₀ _ aN) (nz₀ _ bN) n)
    rw [←id,ord_pow x atOne] at b
    exact b
  have away (x : L) (h : ord x g=0) :
      bonus x-3*ord x d-(ord x k-ord x cost)+|terminalLogSigma data x|≤0 := by
    have e := localRows.away x h
    unfold terminalLogTarget at e
    change ord x g+bonus x-3*ord x d-(ord x k-ord x cost)+|terminalLogSigma data x|≤0 at e
    rwa [h,zero_add] at e
  have uN_0 := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cN : terminalCost s p q r≠0 := inv_ne_zero (mul_ne_zero uN_0 data.det_ne)
  have pos : 0<7*spatialDegree g-24*spatialDegree d-8*spatialDegree k+8*spatialDegree cost+8*b := by
    unfold g d k cost
    rw [spatialDegree_extend _ _ (nz _ data.secondG_ne),spatialDegree_extend _ _ data.den_ne,
      spatialDegree_extend _ _ data.root_ne,spatialDegree_extend _ _ cN]
    exact positive
  exact terminal_power_of_log_budget u j level g d k cost bonus (fun x => ord x zd)
    (terminalLogSigma data) gLo gd zdDiv uOrder near away markers bonus_zero b total pos

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
