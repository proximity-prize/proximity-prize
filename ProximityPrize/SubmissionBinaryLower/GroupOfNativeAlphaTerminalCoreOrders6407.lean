import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.sub (.add (.v 0) (.v 2)) (.v 3)) (.add (.v 0) (.v 1))
private noncomputable def fr1:FQ.R:=.eq (.v 2) (.add (.v 3) (.v 1))
private noncomputable def fr2:FQ.R:=.lt (.add (.v 0) (.v 1)) (.sub (.add (.v 0) (.v 2)) (.v 3))
private noncomputable def fr3:FQ.R:=.lt (.sub (.sub (.v 1) (.v 2)) (.v 3)) (.v 0)
private noncomputable def fr4:FQ.R:=.eq (.v 1) (.add (.add (.v 2) (.v 3)) (.v 0))
private noncomputable def fr5:FQ.R:=.lt (.v 0) (.sub (.sub (.v 1) (.v 2)) (.v 3))
private noncomputable def fr6:FQ.R:=.lt (.sub (.add (.v 4) (.v 1)) (.v 2)) (.v 3)
private noncomputable def fr7:FQ.R:=.eq (.v 1) (.add (.v 2) (.v 0))
private noncomputable def fr8:FQ.R:=.eq (.v 3) (.add (.v 4) (.v 0))
private noncomputable def fr9:FQ.R:=.lt (.v 3) (.sub (.add (.v 4) (.v 1)) (.v 2))
private noncomputable def fr10:FQ.R:=.lt (.neg (.add (.v 1) (.mul 2 (.v 0)))) (.neg (.v 3))
private noncomputable def fr11:FQ.R:=.eq (.add (.v 4) (.v 3)) (.mul 2 (.add (.add (.v 1) (.v 2)) (.v 0)))
private noncomputable def fr12:FQ.R:=.eq (.v 4) (.add (.v 1) (.mul 2 (.v 2)))
private noncomputable def fr13:FQ.R:=.lt (.neg (.v 3)) (.neg (.add (.v 1) (.mul 2 (.v 0))))
private noncomputable def fr14:FQ.R:=.lt (.add (.v 2) (.v 4)) (.add (.v 3) (.v 1))
private noncomputable def fr15:FQ.R:=.eq (.v 4) (.add (.v 3) (.v 0))
private noncomputable def fr16:FQ.R:=.lt (.add (.v 3) (.v 1)) (.add (.v 2) (.v 4))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1],[1,(-1)]⟩,⟨[fr2,fr1],[1,1]⟩,⟨[fr3,fr4],[1,(-1)]⟩,⟨[fr5,fr4],[1,1]⟩]
private theorem frk0:FQ.allOk 4 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr6,fr7,fr8],[1,(-1),1]⟩,⟨[fr9,fr7,fr8],[1,1,(-1)]⟩,⟨[fr10,fr11,fr12],[1,(-1),1]⟩,⟨[fr13,fr11,fr12],[1,1,(-1)]⟩,⟨[fr14,fr7,fr15],[1,1,(-1)]⟩,⟨[fr16,fr7,fr15],[1,(-1),1]⟩]
private theorem frk1:FQ.allOk 5 frc1=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open Polynomial B6407Table4Common B6401Params B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
private noncomputable def geometricNode:I ↪ L:=
 ⟨fun i=> jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
noncomputable def terminalMarkedSites (mark:I→ Prop):Finset L:=
 (Finset.univ.filter mark).map geometricNode
noncomputable def terminalSiteCredit (mark:I→ Prop) (x:L):ℤ:=
 if x∈terminalMarkedSites mark then 1 else 0
theorem terminalSiteCredit_at (mark:I→ Prop) (i:I) (x:L)
  (ix:x=jK (BinaryIRSProfile.domain i)):
  terminalSiteCredit mark x=(if mark i then 1 else 0):=by
 have e:x∈terminalMarkedSites mark↔mark i:=by
  unfold terminalMarkedSites
  rw[Finset.mem_map]
  constructor
  ·rintro ⟨j,hj,hx⟩
   have e:geometricNode j=geometricNode i:=hx.trans ix
   have eq:=geometricNode.injective e
   subst j
   exact (Finset.mem_filter.mp hj).2
  ·intro h
   exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,ix.symm⟩
 simp only[terminalSiteCredit,e]
theorem terminalSiteCredit_exterior (mark:I→ Prop) (x:L)
  (outside: ¬∃ i:I,x=jK (BinaryIRSProfile.domain i)):
  terminalSiteCredit mark x=0:=by
 unfold terminalSiteCredit
 apply if_neg
 intro h
 obtain ⟨i,_,e⟩:=Finset.mem_map.mp h
 exact outside ⟨i,e.symm⟩
theorem sum_terminalSiteCredit (mark:I→ Prop) (s:Finset L) (h:terminalMarkedSites mark⊆s):
  (∑ x∈s,terminalSiteCredit mark x)=((Finset.univ.filter mark).card:ℤ):=by
 unfold terminalSiteCredit
 rw[←Finset.sum_filter]
 have eq:s.filter (·∈terminalMarkedSites mark)=terminalMarkedSites mark:=by
  ext x
  simp only[Finset.mem_filter]
  exact ⟨fun a=> a.2,fun a=> ⟨h a,a⟩⟩
 rw[eq,Finset.sum_const,nsmul_eq_mul,mul_one,terminalMarkedSites,Finset.card_map]
def terminalExceptional (D:KerD45Data) (i:I):Prop:=
 D.k i=2∧(D.gj 2).eval (BinaryIRSProfile.domain i)=0
end
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 625000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (x:K[X]) (h:x≠0):planeMap x≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
theorem terminal_order_triangle {F:Type*} [Field F]
  (x:F) {a b c:FractionRing F[X]} (an:a≠0) (bn:b≠0) (cn:c≠0) (e:a+b=c):
  min (ord x a) (ord x b)≤ ord x c ∧
  min (ord x a) (ord x c)≤ ord x b ∧
  min (ord x b) (ord x c)≤ ord x a:=by
 have e₁:c+-a=b:=by rw[←e,add_comm a b,add_assoc,add_neg_cancel,add_zero]
 have e₂:c+-b=a:=by rw[←e,add_assoc,add_neg_cancel,add_zero]
 have a:=min_le_ord_add x an bn (e.symm ▸ cn)
 have b:=min_le_ord_add x cn (neg_ne_zero.mpr an) (e₁.symm ▸ bn)
 have c:=min_le_ord_add x cn (neg_ne_zero.mpr bn) (e₂.symm ▸ an)
 rw[e] at a
 rw[e₁,ord_neg x an,min_comm] at b
 rw[e₂,ord_neg x bn,min_comm] at c
 exact ⟨a,b,c⟩
namespace NativeAlphaData
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
noncomputable def terminalPolar (A:NativeAlphaData s p q R T):E:=
 (planeMap (C A.gamma))^2*planeMap (D.gj 2)*R^2
theorem TerminalData.terminalV_ne (data:TerminalData A B r):A.terminalV B≠0:=
 div_ne_zero data.root_ne (pow_ne_zero 2 data.den_ne)
theorem TerminalData.terminalZ_ne (data:TerminalData A B r):A.terminalZ B≠0:=
 div_ne_zero (nz _ data.secondG_ne) (pow_ne_zero 3 data.den_ne)
theorem TerminalData.terminalCross_ne (data:TerminalData A B r):A.terminalCross B≠0:=
 mul_ne_zero (nz _ (C_ne_zero.mpr A.gamma_ne)) (nz _ data.cross_ne)
theorem TerminalData.R_ne (data:TerminalData A B r):R≠0:=
 data.R_eq.symm ▸ mul_ne_zero (nz _ data.secondG_ne) data.direction_ne
theorem TerminalData.terminalPhi_ne (data:TerminalData A B r):A.phi≠0:=
 data.phi_eq.symm ▸ mul_ne_zero data.terminalCross_ne data.direction_ne
theorem TerminalData.polar_ne (data:TerminalData A B r):A.terminalPolar≠0:=
 mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (nz _ (C_ne_zero.mpr A.gamma_ne))) (nz _ D.g2_ne_zero))
  (pow_ne_zero 2 data.R_ne)
theorem TerminalData.terminalPolar_sum (data:TerminalData A B r):
  A.terminalK+A.terminalPolar=A.layer.next*planeMap A.G*A.phi:=by
 unfold terminalK terminalPolar
 rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem TerminalData.order_rows (data:TerminalData A B r) (qn:q≠0)
  (p0:s.P0≠0) (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L):
  let o:=ord x (ext A.layer.next)
  let g:=ord x (ext (planeMap A.G))
  let g₁:=ord x (ext (planeMap (A.secondG B)))
  let xx:=ord x (ext (A.terminalD B))
  let wp:=ord x (ext (A.terminalCross B))
  let e₂:=ord x (ext B.next)
  let κ:=ord x (ext A.terminalK)
  let j:=ord x (ext A.terminalPolar)
  let w:=ord x (ext (A.terminalK+A.terminalPolar))
  let f:=ord x (ext A.phi)
  let k:=ord x (ext (nativeDeterminantValue p q r))
  let v:=ord x (ext (A.terminalV B))
  let sc:=ord x (ext data.S)
  let l:= -ord x (ext (nativeShiftedQuotient s q r))
  let a:=ord x (ext (planeMap (D.gj 2)))
  let θ:=ord x (ext (planeMap q))
  let zd:=ord x (ext (planeMap B.den))
  let yd:=ord x (ext (planeMap A.layer.den))
  xx=e₂+wp∧v=κ-2*xx∧k=2*κ∧sc=k+ord x (ext R)-g₁∧j=a+2*ord x (ext R) ∧
  f=w-o-g∧f=wp+ord x (ext R)-g₁∧θ=o+2*g∧l=-(o+2*f) ∧
  (min κ j≤ w∧min κ w≤ j∧min j w≤κ) ∧
  (min (g+zd) (g₁+yd)≤ wp∧min (g+zd) wp≤ g₁+yd∧min (g₁+yd) wp≤ g+zd) ∧
  min (yd+ord x (ext R)) (g+ord x (ext T))≤ f ∧
  zd+ord x (ext R)=g₁+ord x (ext T):=by
 have en (u:E) (hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 have f₁:=en _ A.layer.next_ne
 have f₂:=en _ B.next_ne
 have kap:=en _ data.root_ne
 have d:=en _ data.den_ne
 have wc:=en _ data.terminalCross_ne
 have φ:=en _ data.terminalPhi_ne
 have v:=en _ data.terminalV_ne
 have g₁:=en _ (nz _ data.secondG_ne)
 have zd:=en _ (nz _ B.den_ne)
 have yd:=en _ (nz _ A.layer.den_ne)
 have a:=en _ (nz _ D.g2_ne_zero)
 have ρ:=en _ data.R_ne
 have j:=en _ data.polar_ne
 have k:=en _ data.det_ne
 have u:=en _ data.direction_ne
 have qv:=en _ (nz _ qn)
 have l:=en _ (native_shifted_quotient_nonzero s p0 q r q2 r2)
 have ge:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 have gn:planeMap A.G≠0:=fun z=> nz _ qn (by rw[ge,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have g:=en _ gn
 have gamma:=en _ (nz _ (C_ne_zero.mpr A.gamma_ne))
 have gamma0:=extended_constant_order x A.gamma
 have rw₁:=congrArg (ord x ∘ ext) data.R_eq
 simp only[Function.comp_apply,map_mul,ord_mul x g₁ u] at rw₁
 have rw₂:=congrArg (ord x ∘ ext) data.T_eq
 simp only[Function.comp_apply,map_mul,ord_mul x zd u] at rw₂
 have rw₃:=congrArg (ord x ∘ ext) data.phi_eq
 simp only[Function.comp_apply,map_mul,ord_mul x wc u] at rw₃
 have wEq:=data.terminalPolar_sum
 have wEq':=congrArg ext wEq
 simp only[map_add,map_mul] at wEq'
 have wn:=mul_ne_zero (mul_ne_zero f₁ g) φ
 have we:ext A.terminalK+ext A.terminalPolar=ext (A.terminalK+A.terminalPolar):=(map_add _ _ _).symm
 have wn':ext (A.terminalK+A.terminalPolar)≠0:=(congrArg ext wEq).symm ▸
  (by simpa only [map_mul] using wn:ext (A.layer.next*planeMap A.G*A.phi)≠0)
 have tri:=terminal_order_triangle x kap j wn' we
 have wOrd:=congrArg (ord x ∘ ext) wEq
 simp only[Function.comp_apply,map_mul,ord_mul x (mul_ne_zero f₁ g) φ,ord_mul x f₁ g] at wOrd
 have qOrd:=congrArg (ord x ∘ ext) ge
 simp only[Function.comp_apply,map_mul,map_pow,ord_mul x f₁ (pow_ne_zero 2 g),ord_pow x g] at qOrd
 have Eq:=congrArg (ord x ∘ ext) data.E_eq
 simp only[Function.comp_apply,map_mul,map_pow,ord_mul x qv l,ord_mul x f₁ g,
  ord_mul x (mul_ne_zero f₁ g) φ,ord_pow x (mul_ne_zero (mul_ne_zero f₁ g) φ)] at Eq
 have cEq:=congrArg ext data.cross_eq
 simp only[map_mul,map_add] at cEq
 have cOrd:=terminal_order_triangle x (mul_ne_zero g zd) (mul_ne_zero g₁ yd) wc cEq.symm
 rw[ord_mul x g zd,ord_mul x g₁ yd] at cOrd
 have phiLine:A.phi=planeMap A.layer.den*R+planeMap A.G*T:=rfl
 have pp:=congrArg ext phiLine
 simp only[map_add,map_mul] at pp
 have tn:=en _ (data.T_eq.symm ▸ mul_ne_zero (nz _ B.den_ne) data.direction_ne)
 have phiOrd:=(terminal_order_triangle x (mul_ne_zero yd ρ) (mul_ne_zero g tn) φ pp.symm).1
 rw[ord_mul x yd ρ,ord_mul x g tn] at phiOrd
 dsimp only
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cOrd,phiOrd,?_⟩
 ·unfold terminalD
  rw[map_mul,ord_mul x f₂ wc]
 ·unfold terminalV
  rw[map_div₀,map_pow,ord_div x kap (pow_ne_zero 2 d),ord_pow x d]
  rfl
 ·have eq:=congrArg (ord x ∘ ext) data.det
  simpa only [Function.comp_apply,map_pow,ord_pow x kap,Nat.cast_ofNat] using eq
 ·unfold TerminalData.S
  rw[map_mul,ord_mul x k u]
  exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f4 ProximityPrize.SubmissionBinaryLower.frk0 0 ⟨ζ,rw₁,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f4 ProximityPrize.SubmissionBinaryLower.frk0 1 ⟨ζ,rw₁,trivial⟩)
 ·unfold terminalPolar
  rw[map_mul,map_mul,map_pow,map_pow,ord_mul x (mul_ne_zero (pow_ne_zero 2 gamma) a) (pow_ne_zero 2 ρ),
   ord_mul x (pow_ne_zero 2 gamma) a,ord_pow x gamma,ord_pow x ρ,gamma0,mul_zero,zero_add]
  rfl
 ·exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f4 ProximityPrize.SubmissionBinaryLower.frk0 2 ⟨ζ,wOrd,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f4 ProximityPrize.SubmissionBinaryLower.frk0 3 ⟨ζ,wOrd,trivial⟩)
 ·exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f5 ProximityPrize.SubmissionBinaryLower.frk1 0 ⟨ζ,rw₁,rw₃,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f5 ProximityPrize.SubmissionBinaryLower.frk1 1 ⟨ζ,rw₁,rw₃,trivial⟩)
 ·exact qOrd
 ·have e:ord x (ext (planeMap q))+ord x (ext (nativeShiftedQuotient s q r))=
    2*(ord x (ext A.layer.next)+ord x (ext (planeMap A.G))+ord x (ext A.phi)):=Eq
  have qr:ord x (ext (planeMap q))=ord x (ext A.layer.next)+2*ord x (ext (planeMap A.G)):=by
   simpa only [Nat.cast_ofNat] using qOrd
  exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f5 ProximityPrize.SubmissionBinaryLower.frk1 2 ⟨ζ,e,qr,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f5 ProximityPrize.SubmissionBinaryLower.frk1 3 ⟨ζ,e,qr,trivial⟩)
 ·exact tri
 ·exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f5 ProximityPrize.SubmissionBinaryLower.frk1 4 ⟨ζ,rw₁,rw₂,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f5 ProximityPrize.SubmissionBinaryLower.frk1 5 ⟨ζ,rw₁,rw₂,trivial⟩)
