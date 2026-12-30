import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
set_option Elab.async false
set_option linter.all false
section ProofsMarkAt71
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
noncomputable section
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
open ucn in
private theorem EZ0 (D:Mt) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x/\
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.uqE 1).trans (ucP.ulj D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ucP.ulj D 2).symm
 rw[coeff_map,coeff_map,a3,a5]
 exact ⟨rfl,rfl⟩
private theorem K5 (v:K[X]) (x:K) (n:v≠0) (h:2<=v.rootMultiplicity x):
  v.eval x=0/\v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 .rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
noncomputable def GAA (D:Mt):Finset L:=
 (u2S D).map
  ⟨fun i=>(algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h=>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def Er3 (D:Mt) (x:L):ℤ:=
 if x∈GAA D then 1 else 0
theorem Jty (S:Finset L):
  ((∑ x∈S,Er3 D x:ℤ):ℚ)<=SV A B r 22:=by
 unfold Er3
 rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈GAA D)⊆GAA D:=
  fun _ h=>(Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(GAA D).card=(u2S D).card:=by
  rw[GAA,Finset.card_map]
 rw[eq] at le
 change _<=((u2S D).card:ℚ)
 exact_mod_cast le
private theorem K4 {n:lI} (p:AIk .one n)
 (hk:n.tE=6)
 (hr:2*n.Xq+n.RE=7)
 (hw:n.Np-n.W4=13)
 (hg:n.Np=8) (ha:n.leading=4):n.middle<0:=by
 have sr:n.AVK+2*n.ABa=7:=by
  have h:=p.Zd
  have z:=p.AmH
  omega
 have shift:=p.CLx
 have XC:=p.XC
 have phi:=p.BJv
 have low:=p.CcU
 have det:=p.det_eq
 have OJ:=p.EGZ
 have MO:=p.B84
 rw[p.umD] at MO
 unfold lI.AXk at MO
 unfold lI.ATJ at low OJ MO
 simp only [ZR.lowAllowance] at shift low OJ MO
 have j:n.AI5=7/\ n.AGU=12 \/
      7<=n.AI5/\ 12<=n.AGU/\ n.AGU=n.AI5+5:=by
  have:=p.Bxn
  omega
 by_contra! mid
 have f:=p.A0I
 have fo:=p.A1c
 have w:=p.tX
 have cr:=p.DZf
 have d1:=p.AmB
 have d2:=p.BFv
 have b:=p.Zd
 have e:=p.A7M
 omega
theorem GBG (data:A.AFC B r) (input:AaX A r) (x:L)
  (hb:uem D x=1) (hk:ord x (ext A.AY2)=6)
  (hr:2*ord x (ext (A.AZE B))+ord x (ext (A.AHp B))=7)
  (hw:ord x (ext (KT (A.WT B)))-ord x (ext R)=13)
  (hg:ord x (ext (KT (A.WT B)))=8)
  (ha:ord x (ext (KT (D.gj 2)))=4):1<=Er3 D x:=by
 have z:x∈ui8 D:=by by_contra hn;simp [uem,hn] at hb
 obtain ⟨i,hi,ix⟩:=Finset.mem_map.mp z
 have one:=(Finset.mem_filter.mp hi).2
 have BTm:x=(algebraMap K L) (BinaryIRSProfile.domain i):=ix.symm
 have site:BYj D x .one:=.one i BTm one
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x site
 have small:=K4 pr hk hr hw hg ha
 have me:=site.site_values.1
 change ord x (ext (KT LY))=1 at me
 change ord x (ext (KT (D.gj 1)))-ord x (ext (KT LY))<0 at small
 rw[me,BTm,ucj,<-eq_rootMultiplicity_map (algebraMap K L).injective] at small
 have nr:(D.gj 1).eval (BinaryIRSProfile.domain i)≠0:=by
  intro h
  have:0<(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=(rootMultiplicity_pos input.bn).mpr h
  omega
 rw[BTm,ucj,<-eq_rootMultiplicity_map (algebraMap K L).injective] at ha
 have ADK:2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by omega
 have zd:=K5 _ _ D.ucc ADK
 have h4:(D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0:=by
  rw [coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2]
  exact zd.1
 have hn:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0:=by
  intro h
  have h2:=congrArg (fun a:K[X]=>a.coeff 2) h
  rw [coeff_map,show D.f1.coeff 2=D.gj 1 from D.ukh 1,coeff_zero] at h2
  exact nr h2
 have hd:(D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).natDegree<4:=by
  have hu:=(natDegree_map_le (f:=evalRingHom (BinaryIRSProfile.domain i)) (p:=D.f1)).trans D.uhq.le
  apply lt_of_le_of_ne hu
  intro eq
  exact leadingCoeff_ne_zero.mpr hn (by rw [leadingCoeff,eq];exact h4)
 have cond:i∈u2S D:=Finset.mem_filter.mpr
  ⟨Finset.mem_univ _,one,hn,hd,(EZ0 D _).2.trans zd.2⟩
 have mem:x∈GAA D:=Finset.mem_map.mpr ⟨i,cond,BTm.symm⟩
 simp only[Er3,if_pos mem,le_refl]
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMarkAt71
section ProofsOuterAt72
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
noncomputable section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 420000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
local notation "jK" => (algebraMap K L)
local notation (priority:=high) "X" => Polynomial.X
private theorem K7 (x:L) (a:L[X]) (an:a≠0) (m:a.rootMultiplicity x=1):
 a.eval x=0/\ a.derivative.eval x≠0:=by
 have h:a.eval x=0:=(rootMultiplicity_pos an).mp (by omega)
 refine ⟨h,?_⟩
 obtain ⟨u,hu⟩:=(dvd_iff_isRoot.mpr h:X-C x∣a)
 rw[hu,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
 intro hz
 obtain ⟨v,hv⟩:=(dvd_iff_isRoot.mpr hz:X-C x∣u)
 have tw:2<=a.rootMultiplicity x:=(le_rootMultiplicity_iff an).mpr
  ⟨v,by rw[hu,hv,sq,mul_assoc]⟩
 omega
private theorem K3 (x:L) (a b p:K[X]) (ha:(a.map jK).eval x=0)
 (hd:(a.map jK).derivative.eval x≠0)
 (eq:p^2=(a*b).derivative) (hp:(p.map jK).eval x=0):
 (b.map jK).eval x=0:=by
 have h:=congrArg (fun g:K[X]=>(g.map jK).eval x) eq
 rw[Polynomial.map_pow,<-derivative_map,Polynomial.map_mul,derivative_mul,eval_pow,hp,zero_pow (by decide),
    eval_add,eval_mul,eval_mul,ha,zero_mul,add_zero] at h
 exact (mul_eq_zero.mp h.symm).resolve_left hd
private theorem K6 {n:lI} (p:AIk .Apr n)
 (hr:2*n.Xq+n.RE=6)
 (hg:n.Np=8):n.AI5=6:=by
 have cn:=p.A3N
 have c:0<=n.AVK:=by simpa [ZR.lowAllowance] using p.uiX
 have d:=p.AmH
 have e:=p.Zd
 have f:=p.tX
 have s:=p.AmB
 have a:=p.DZf
 have b:=p.DO0
 omega
theorem SUm (data:A.AFC B r) (input:AaX A r) (x:L)
  (hk:ord x (ext A.AY2)=7)
  (hr:2*ord x (ext (A.AZE B))+ord x (ext (A.AHp B))=6)
  (he:ord x (ext (A.AHp B))=0)
  (hg:ord x (ext (KT (A.WT B)))=8)
  (ha:ord x (ext (KT (D.gj 2)))=1):
  (¬ ∃ i:BinaryIRSProfile.Index,x=jK (BinaryIRSProfile.domain i))/\
  ((D.gj 2).map jK).eval x=0/\ ((D.gj 2).map jK).derivative.eval x≠0/\
  ((D.gj 1).map jK).eval x=0/\ ((D.gj 0).map jK).eval x=0:=by
 obtain ⟨kind,AGx⟩:=ujT D input.Kw x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x AGx
 have non:kind.isNode≠1:=by
  intro eq
  have hh:=pr.BO2 eq
  change ord x (ext (A.AHp B))=(if 0<ord x (ext (KT (A.WT B))) then 1 else 0) at hh
  clear * - hh he hg;omega
 cases AGx<;>try exact False.elim (non rfl)
 rename_i away
 have hq:ord x (ext (KT q))=6:=K6 pr hr hg
 have K2:(q.map jK).eval x=0:=by
  rw[ucj] at hq
  exact (rootMultiplicity_pos (map_ne_zero input.qn)).mp (by omega)
 have BLD:(p.map jK).eval x=0:=by
  have CfD:ord x (ext (udG p q r))=2*ord x (ext A.AY2):=pr.det_eq
  have mn:ext (KT LY)≠0:=by
   apply (_root_.map_ne_zero _).mpr
   have nn:LY≠0:=fun h=>by have t:=ucP.udu;rw[h,natDegree_zero] at t;omega
   exact fun e=>nn ((IsFractionRing.injective K[X] E) (by simpa [KT] using e))
  have kn:ext A.AY2≠0:=(_root_.map_ne_zero _).mpr data.C6Z
  have dn:ext (udG p q r)≠0:=by rw[data.det,map_pow];exact pow_ne_zero _ kn
  let u:=p^2+q*r
  have eq:ext (KT u)=ext (udG p q r)*(ext (KT LY))^2:=by
   unfold u udG
   rw[map_div₀,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ mn)]
   simp only [map_add,map_pow,map_mul]
  have pos:0<ord x (ext (KT u)):=by
   rw[eq,Tp x dn (pow_ne_zero _ mn),Vj x mn,CfD,hk,usX x away]
   norm_num
  rw[ucj] at pos
  have up:0<(u.map jK).rootMultiplicity x:=by omega
  have un:u.map jK≠0:=fun z=>by rw[z,rootMultiplicity_zero] at up;omega
  have ev:(u.map jK).eval x=0:=(rootMultiplicity_pos un).mp up
  unfold u at ev
  rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,eval_add,eval_mul,eval_pow,K2,zero_mul,add_zero] at ev
  exact sq_eq_zero_iff.mp ev
 rw[ucj] at ha
 obtain ⟨az,ad⟩:=K7 x ((D.gj 2).map jK) (map_ne_zero D.ucc) (by exact_mod_cast ha)
 exact ⟨away,az,ad,K3 x (D.gj 2) (D.gj 1) q az ad input.q2 K2,K3 x (D.gj 2) (D.gj 0) p az ad input.p2 BLD⟩
noncomputable def CdS (D:Mt) (x:L):ℤ:=
 if x∈uiU.Bmr D then 1 else 0
theorem GB2 (S:Finset L):
  ((∑ x∈S,CdS D x:ℤ):ℚ)<=SV A B r 25:=by
 unfold CdS
 rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈uiU.Bmr D)⊆uiU.Bmr D:=fun _ h=>(Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 change _<=((uiU.Bmr D).card:ℚ)
 exact_mod_cast le
theorem EOg (data:A.AFC B r) (input:AaX A r) (x:L)
  (hk:ord x (ext A.AY2)=7)
  (hr:2*ord x (ext (A.AZE B))+ord x (ext (A.AHp B))=6)
  (he:ord x (ext (A.AHp B))=0)
  (hg:ord x (ext (KT (A.WT B)))=8)
  (ha:ord x (ext (KT (D.gj 2)))=1):1<=CdS D x:=by
 obtain ⟨away,az,ad,bz,cz⟩:=SUm data input x hk hr he hg ha
 have e:x∈uiU.Bmr D:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
    ((mem_roots (map_ne_zero D.ucc)).mpr az),away,ad,bz,cz⟩
 unfold CdS;rw[if_pos e]
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsOuterAt72
