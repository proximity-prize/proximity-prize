import ProximityPrize.SubmissionBinaryLower.PackOfFourthMoveCharge47
import ProximityPrize.SubmissionBinaryLower.EvenCarrier48
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2700000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}


open AstraLog6430

theorem tEven49 {kind : TerminalSiteKind} {n : TerminalPointNumbers} {bc c P d B m : ℤ}
    (pr : TerminalPointRows kind n)
    (raw : TPoint47 d kind n B m)
    (bcz : kind=.zero → bc=0)
    (st : EvenReal48 P kind.lowAllowance bc kind.threeCredit n.determinantRoot
      (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
      n.leading n.secondNumerator c)
    (hP : 16≤ P) (hc:c=n.secondNumerator-P*((n.secondNumerator/P)%2)) :
    EvenReal48 P kind.lowAllowance bc kind.threeCredit (n.determinantRoot-2*d)
      (2*n.terminalDenominator+n.finalSource-3*d+d%2) n.finalSource (n.secondNumerator-n.firstDirection-d+d%2)
      (n.leading-4*d+2*(d%2)) n.secondNumerator c := by
  let G:=n.secondNumerator
  let w:=n.secondNumerator-n.firstDirection-d+d%2
  let r:=2*n.terminalDenominator+n.finalSource-3*d+d%2
  let kd:=n.determinantRoot-2*d
  let a:=n.leading-4*d+2*(d%2)
  let δ:=kind.lowAllowance
  have sh:=raw.normalize pr
  have vn:=raw.three
  have i0 : 0≤δ:=st.ii
  have bp:=sh.basic st.gnon
  refine ⟨⟨⟨st.ii,st.bi,st.bn,st.vn,st.iv,st.en,st.eu,sh.parity,bp.1,bp.2.1,raw.so pr bc st.bi bcz⟩,
    sh.lead,fun h => by omega,st.cn,?_,st.gdiv,?_⟩,st.gnon,st.zsrc,fun z =>(sh.atZero z).2.2,fun _ h => by omega,
    fun z hz=>((sh.atZero z).2.1 hz).le,st.gsrc⟩
  · change P ∣ 2*(kd-r+w)
    rw [show kd-r+w=n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection) by unfold kd r w;ring]
    exact st.gap
  by_cases hw:w≤ r+δ
  · exact Or.inl hw
  have gn : 0< G := by
    have ne:G≠0:=fun z=>hw (sh.atZero z).1
    exact lt_of_le_of_ne st.gnon (Ne.symm ne)
  have he : n.crossPolynomial< G := by
    by_contra! h
    exact hw ((sh.atFar gn h).2.trans (le_add_of_nonneg_right i0))
  have ge : 16≤ G := by
    obtain ⟨q,hq⟩:=st.gdiv
    change G=P*q at hq
    have qp:0< q:=by by_contra! h; nlinarith only [h,hq,hP,gn]
    exact hP.trans (by nlinarith only [hq,hP,show 1≤ q from qp])
  have hf : a+2*G-w-r≤0 := by
    by_contra! h
    have eq:kd=r-w:=by
      have t:=sh.triP
      have u:=sh.triK
      have b:=(sh.cross gn).1 he
      have g:=sh.pay
      change r=_ at g
      change min kd (_-w)≤ a+2*G-2*w at t
      change min (a+2*G-2*w) (_-w)≤ kd at u
      have y:=sh.triS
      change min kd (a+2*G-2*w)≤_-w at y
      clear * - h t u b g y
      omega
    have := sh.atNear gn he eq
    change 3*w≤2*r+3*δ at this
    have br:0≤ r:=bp.1
    omega
  obtain ⟨we,wu,wp⟩:=sh.atMain ge he hf (by change r< w; omega)
  right
  refine ⟨we,by rw [vn,mul_zero,sub_zero]; exact wu,wp,?_⟩
  obtain ⟨_,hg,hc⟩:=charge_properties P _ c hP st.gnon st.gdiv hc
  rcases hg with h|h|h
  · exact False.elim (by change G=0 at h;omega)
  · exact Or.inl h
  exact Or.inr ⟨h,(hc h).1⟩
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
