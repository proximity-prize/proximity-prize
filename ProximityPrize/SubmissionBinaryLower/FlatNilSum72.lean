import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.LogAccount72
import ProximityPrize.SubmissionBinaryLower.FlatRatio72
import ProximityPrize.SubmissionBinaryLower.FlatSite72
import ProximityPrize.SubmissionBinaryLower.FlatZero72
import ProximityPrize.SubmissionBinaryLower.RatioStep70
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
theorem SEI {kind:ZR} {s:lI} {db dp dt b u n D:ℤ}
  (pr:AIk kind s) (mv:ukf db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading s.kU u n D)
  (K3:0<=db) (tw:(s.RE+u)%8<=1)
  (nd:u=0 ->0<n ->0<s.Np ->n-n%2<=D/\ (D+s.RE<=0 \/8∣D+2*s.RE))
  (ds:s.kU+s.leading+2*s.Np-(s.Np-s.W4)-
    (2*s.Xq+s.RE)-s.RE-1<=D+u):
  let k:=s.tE
  let e:=s.RE
  let r:=2*s.Xq+e
  let g:=s.Np
  let w:=g-s.W4
  let i:=kind.lowAllowance
  404*db+316*dp-632*dt<=157*k+159*r-2*e+69*w-298*g+88*i+157*D:=by
 dsimp only
 have ok:=SDW ft tw nd ds
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,_,_,_⟩
 .simpa using ok
 .obtain ⟨k,r,w,e⟩:=raw.RA pr
  have ou:=ft.ord
  have zd:=ft.zd
  norm_num at ou zd
  have hd:=ft.lo
  have gg:=raw.noG
  have lo:=raw.low
  clear * - k r w e ou zd hd gg lo
  omega
 clear * - ok;omega
end ProximityPrize.SubmissionBinaryLower.T60
end
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
open scoped Matrix
set_option maxRecDepth 7500
private theorem K2 {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:AAa (ext (KT v))⊆S):
  (∑ x∈S,ord x (ext (KT v)))=(v.natDegree:ℤ):=by
 have nz:KT v≠0:=fun he=>
  vn ((IsFractionRing.injective K[X] E) (by simpa [KT] using he))
 rw[yA _ S hv,uec _ _ nz,AAJ]
set_option maxHeartbeats 4700000 in
theorem SEH (data:A.AFC B r) (input:AaX A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5))
  (Aw0:(J*e).derivative≠0)
  (f:EL) (df:Ou f≠0) (hf:rho data=f^(2^0))
  (MG Qw root:K[X]) (tn:root≠0) (cn:MG≠0) (pn:Qw≠0)
  (AT3:∀ data:A.AFC B r,um0 data MG Qw root)
  (h3:Z5.EHh (ext (A.AHp B)) f)
  (A0X:Ou (ext (KT (D.gj 1)/KT LY)*ext data.direction)=0)
  (bc:Ou (uuL A B)=0)
  :H9h (SV A B r) MG.natDegree Qw.natDegree root.natDegree:=by
 let y₀:=ext (A.AHp B)
 let S:=CLn A B ∪ AAa (Ou f/f)
 have hp:=CWZ data input 5 0 (by decide) (.inr (by decide)) J e Jn en lB Zm f df hf
 have fn:=Z5.nz df
 obtain ⟨δ,de,ON⟩:=MyG data input J e Jn en lB Zm Aw0 f df hf h3
 let χ:=Ou (uuL A B)
 let den:=ext (KT B.den)
 let BGU:=ext (KT (A.WT B))
 let AOG:=S ∪ AAa δ ∪ AAa χ ∪ AAa den ∪
   AAa (ext (KT root)) ∪ AAa (ext (KT MG)) ∪
   AAa (ext (KT Qw))
 have le:S⊆AOG:=by dsimp only[AOG];intro x hx;simp[hx]
 have ac:=AG2 data input 5 J e Jn en lB Zm Aw0 AOG (Finset.subset_union_left.trans le)
 have dn:=CRU f fn df AOG (Finset.subset_union_right.trans le)
 have ts:=K2 tn AOG (by dsimp only[AOG];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have cs:=K2 cn AOG (by dsimp only[AOG];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have ps:=K2 pn AOG (by dsimp only[AOG];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have pt (x:L):
    let k:=ord x (ext A.AY2)
    let e:=ord x (ext (A.AHp B))
    let r:=2*ord x (ext (A.AZE B))+e
    let g:=ord x (ext (KT (A.WT B)))
    let w:=g-ord x (ext R)
    let i:=oM D x
    let b:=uem D x
    let v:=udQ D x
    let d:=ord x (Ou f/f)
    404*ord x (ext (KT MG))+316*ord x (ext (KT Qw))-632*ord x (ext (KT root))<=157*k+159*r-2*e+69*w-298*g+88*i+157*d:=by
   obtain ⟨kind,site⟩:=ujT D input.Kw x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.Kw input.ADn x site
   obtain ⟨_,ai,av⟩:=site.site_values
   have ft:=hp x
   rw[ai,av] at ft
   dsimp only
   rw[ai]
   have nn:0<=ord x (ext (KT MG)):=by
    rw[ucj];exact Int.natCast_nonneg _
   have st:=ON x
   have parts:=MxZ data x J e lB Zm df hf pr A0X
   have pm:=AT3 data x m kind site pr
   have eq:=parts.1 bc
   have cost:=SEI (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (Ou f/f)) pr pm ft nn st.1 st.2.1 eq
   exact cost
 have KX:=Finset.sum_le_sum (s:=AOG) (fun x _=>pt x)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,ts,cs,ps] at KX
 exact SEG ac dn KX
end ProximityPrize.SubmissionBinaryLower.T60
