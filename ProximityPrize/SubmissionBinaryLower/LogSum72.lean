import ProximityPrize.SubmissionBinaryLower.FlatSite72
import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.LogAccount72
import ProximityPrize.SubmissionBinaryLower.ContactFee72
import ProximityPrize.SubmissionBinaryLower.LogToll72
set_option Elab.async false
set_option linter.all false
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
theorem TGy (data:A.AFC B r) (input:AaX A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5))
  (Aw0:(J*e).derivative≠0)
  (f:EL) (df:Ou f≠0) (hf:rho data=f^(2^0))
  (h3:Z5.EHh (ext (A.AHp B)) f)
  (MG Qw root:K[X]) (tn:root≠0) (cn:MG≠0) (pn:Qw≠0)
  (AT3:∀ data:A.AFC B r,um0 data MG Qw root)
  (A0X:Ou (ext (KT (D.gj 1)/KT LY)*ext data.direction)≠0)
  :MsN (SV A B r) MG.natDegree Qw.natDegree root.natDegree:=by
 let y₀:=ext (A.AHp B)
 let S:=CLn A B ∪ AAa (Ou f/f)
 have hp:=CWZ data input 5 0 (by decide) (.inr (by decide)) J e Jn en lB Zm f df hf
 obtain ⟨δ₁,δ₂,_,_,ON⟩:=LYq data input J e Jn en lB Zm Aw0 f df hf h3
 have fn:=Z5.nz df
 let l:=ext (KT (D.gj 1)/KT LY)
 let AUl:=l*ext data.direction
 let Λ:=Ou AUl/AUl
 let AOG:=S ∪ AAa Λ ∪ AAa l ∪
   AAa (ext (KT root)) ∪ AAa (ext (KT MG)) ∪
   AAa (ext (KT Qw)) ∪ AAa (ext (KT B.den))
 have le:S⊆AOG:=by dsimp only[AOG];intro x hx;simp[hx]
 have ac:=AG2 data input 5 J e Jn en lB Zm Aw0 AOG (Finset.subset_union_left.trans le)
 have dn:=CRU f fn df AOG (Finset.subset_union_right.trans le)
 have ts:=K2 tn AOG (by dsimp only[AOG];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have cs:=K2 cn AOG (by dsimp only[AOG];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have ps:=K2 pn AOG (by dsimp only[AOG];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have bs:=K2 B.ASI AOG (by dsimp only[AOG];intro x hx;simp only[Finset.mem_union,hx,true_or,or_true])
 have bq:((∑ x∈AOG,ord x (ext (KT B.den)):ℤ):ℚ)=
    (SV A B r 18-SV A B r 19)/2:=by
   rw[bs]
   exact uqq
 have hw:=DPG false data input 5 0 (by decide) (by decide) (by simp) J e Jn en lB Zm f df hf
 have hi:(((∑ x∈AOG,ord x Λ)+(∑x∈AOG,ord x l):ℤ):ℚ)≤SV A B r 9:=by
   have hΛ:=CRU AUl (Z5.nz A0X) A0X AOG (by dsimp only[AOG];intro x hx;simp[Λ,hx])
   change (∑ x∈AOG,ord x Λ)≤0 at hΛ
   have lc:AAa l⊆AOG:=by dsimp only[AOG];intro x hx;simp[hx]
   have ByO:=ucP.udu
   have nn:LY≠0:=by intro z;rw[z,natDegree_zero] at ByO;omega
   have nz:=AXR input.bn
   have nn':=AXR nn
   have ql:((∑x∈AOG,ord x l:ℤ):ℚ)=SV A B r 9:=by
    rw[yA l AOG lc]
    unfold l
    rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
       AAJ,AAJ,ByO]
    rfl
   rw[←ql]
   exact Int.cast_le.mpr (add_le_of_nonpos_left hΛ)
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
    27*ord x (ext (KT MG))+16*ord x (ext (KT Qw))-32*ord x (ext (KT root))≤9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*d+2*(ord x Λ+ord x l)∧
    0≤7*k+7*r-6*e-3*w-7*g+48*i-8*b-20*v+7*d+3*(ord x Λ+ord x l)+
      35*ord x (ext (KT B.den)):=by
   obtain ⟨kind,site⟩:=ujT D input.Kw x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.Kw input.ADn x site
   obtain ⟨_,ai,av⟩:=site.site_values
   have ft:=hp x
   have mid:=uqy data input x ft
   rw[ai,av] at ft mid
   dsimp only
   rw[ai,av]
   have nn:0≤ord x (ext (KT MG)):=by
    rw[ucj];exact Int.natCast_nonneg _
   have MO:=Rqh data input x e Zm hf pr A0X
   have pm:=AT3 data x m kind site pr
   have cost:=SOZ (h:=ord x Λ+ord x l) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (Ou f/f)) pr pm ft mid (fun hu _=>Z5.DE8 df x hu) nn MO
   have AV0:=OJQ data input x J e lB Zm df hf pr A0X
   have ct:HRi (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE)
      (data.pointNumbers x m).RE ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4)
      (data.pointNumbers x m).Np (data.pointNumbers x m).leading (data.pointNumbers x m).kU
      (data.pointNumbers x m).middle (data.pointNumbers x m).AOs (data.pointNumbers x m).ABa
      (ord x f) (ord x (f+1)) (ord x (Ou f/f)) (ord x Λ+ord x l)∨
    HSI (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE)
      (data.pointNumbers x m).RE ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4)
      (data.pointNumbers x m).Np (data.pointNumbers x m).leading (data.pointNumbers x m).kU
      (data.pointNumbers x m).middle (data.pointNumbers x m).AOs (data.pointNumbers x m).ABa
      (ord x f) (ord x (f+1)) (ord x (Ou f/f)) (ord x (Ou (uuL A B))) (ord x Λ+ord x l):=by
    by_cases dz:Ou (uuL A B)=0
    ·exact .inl (AV0.1 dz)
    exact .inr (AV0.2 dz)
   have sr:=u26 data input x
   have src:(data.pointNumbers x m).Np=0→(data.pointNumbers x m).RE=1→
       kind.lowAllowance+kind.threeCredit=0:=by
    rw[ai,av] at sr
    have ii:=ft.st.ii
    have iv:=ft.st.iv
    have vn:=ft.st.vn
    intro gz e0
    have p:=sr gz
    change (kind.lowAllowance=1∨kind.threeCredit=1)→(data.pointNumbers x m).RE=0 at p
    clear * - p ii iv vn e0
    omega
   have an:=pr.BL8
   have mb:=pr.Avg
   have AA0:=IEh data x df hf pr 0 (by clear * - an;omega) (by clear * - mb;omega)
   simp only[mul_zero,add_zero] at AA0
   have node:=(EOj data input x (hw x)).node
   rw[ai] at node
   have st:=ON x
   refine ⟨cost,?_⟩
   have extra:=OHt pr ft mid st.1 st.2.1
     (fun u0 np gp=>(st.2.2.2.2 u0 np gp).1) AA0 src (EOk pr) node MO ct
   simpa only [Ym.AFC.pointNumbers,Ym.AHp] using extra
 have KX:=Finset.sum_le_sum (s:=AOG) (fun x _=>(pt x).1)
 have extra:=Finset.sum_le_sum (s:=AOG) (fun x _=>(pt x).2)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,ts,cs,ps] at KX
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at extra
 exact SO3 ac dn KX hi extra bq
end ProximityPrize.SubmissionBinaryLower.T60
