import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.TSpill73
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end
section
section ProofsMarkAt71
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
noncomputable section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open ucn in
private theorem qdw (D:ubN) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x/\
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.uqE 1).trans (ucP.ulj D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ucP.ulj D 2).symm
 rw[coeff_map,coeff_map,a3,a5]
 exact ⟨rfl,rfl⟩
private theorem uB7Z (v:K[X]) (x:K) (n:v≠0) (h:2<= v.rootMultiplicity x):
  v.eval x=0/\v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
noncomputable def jLs (D:ubN):Finset L:=
 (u2S D).map
  ⟨fun i =>(algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def zEr (D:ubN) (x:L):ℤ:=
 if x∈jLs D then 1 else 0
theorem uCWr (S:Finset L):
  ((∑ x∈S,zEr D x:ℤ):ℚ)<=terminalCoordinates A B r 22:=by
 unfold zEr
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈jLs D)⊆jLs D:=
  fun _ h =>(Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(jLs D).card=(u2S D).card:=by
  rw[jLs,Finset.card_map]
 rw[eq] at le
 change _ <= ((u2S D).card:ℚ)
 exact_mod_cast le
private theorem mid71 {n:TerminalPointNumbers} (p:TerminalPointRows .one n)
 (hk:n.determinantRoot=6)
 (hr:2*n.terminalDenominator+n.finalSource=7)
 (hw:n.secondNumerator-n.firstDirection=13)
 (hg:n.secondNumerator=8) (ha:n.leading=4):n.middle<0:=by
 have sr:n.firstCoefficient+2*n.crossPolynomial=7:=by
  have h:=p.second_factor
  have z:=p.D_eq
  omega
 have shift:=p.shift_cap
 have loss:=p.loss
 have phi:=p.phi_eq
 have low:=p.determinant_lower
 have det:=p.det_eq
 have pol:=p.polar_exact
 have fee:=p.middle_plane
 rw[p.umD] at fee
 unfold TerminalPointNumbers.middlePayment at fee
 unfold TerminalPointNumbers.halfPole at low pol fee
 simp only [TerminalSiteKind.lowAllowance] at shift low pol fee
 have j:n.wronskianOrder=7/\n.effectivePole=12\/
      7<=n.wronskianOrder/\12<=n.effectivePole/\n.effectivePole=n.wronskianOrder+5:=by
  have:=p.effective_pole_nonneg
  omega
 by_contra! mid
 have f:=p.first_factor
 have fo:=p.first_source_simple
 have w:=p.wronskian
 have cr:=p.cross_low
 have d1:=p.first_denominator_nonneg
 have d2:=p.second_denominator_nonneg
 have b:=p.second_factor
 have e:=p.second_source_simple
 omega
theorem jMF (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hb:uem D x=1) (hk:ord x (ext A.terminalK)=6)
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))=7)
  (hw:ord x (ext (planeMap (A.secondG B)))-ord x (ext R)=13)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (ha:ord x (ext (planeMap (D.gj 2)))=4):1<=zEr D x:=by
 have z:x∈ui8 D:=by by_contra hn;simp [uem,hn] at hb
 obtain ⟨i,hi,ix⟩:=Finset.mem_map.mp z
 have one:=(Finset.mem_filter.mp hi).2
 have atNode:x=(algebraMap K L) (BinaryIRSProfile.domain i):=ix.symm
 have site:TerminalSiteAt D x .one:=.one i atNode one
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 have small:=mid71 pr hk hr hw hg ha
 have me:=site.site_values.1
 change ord x (ext (planeMap Ndom))=1 at me
 change ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))<0 at small
 rw[me,atNode,ucj,<-eq_rootMultiplicity_map (algebraMap K L).injective] at small
 have nr:(D.gj 1).eval (BinaryIRSProfile.domain i)≠0:=by
  intro h
  have:0<(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=(rootMultiplicity_pos input.bn).mpr h
  omega
 rw[atNode,ucj,<-eq_rootMultiplicity_map (algebraMap K L).injective] at ha
 have lead:2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by omega
 have zd:=uB7Z _ _ D.ucc lead
 have h4:(D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0:=by
  rw [coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2]
  exact zd.1
 have hn:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0:=by
  intro h
  have h2:=congrArg (fun a:K[X] =>a.coeff 2) h
  rw [coeff_map,show D.f1.coeff 2=D.gj 1 from D.ukh 1,coeff_zero] at h2
  exact nr h2
 have hd:(D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).natDegree<4:=by
  have hu:=(natDegree_map_le (f:=evalRingHom (BinaryIRSProfile.domain i)) (p:=D.f1)).trans D.uhq.le
  apply lt_of_le_of_ne hu
  intro eq
  exact leadingCoeff_ne_zero.mpr hn (by rw [leadingCoeff,eq];exact h4)
 have cond:i∈u2S D:=Finset.mem_filter.mpr
  ⟨Finset.mem_univ _,one,hn,hd,(qdw D _).2.trans zd.2⟩
 have mem:x∈jLs D:=Finset.mem_map.mpr ⟨i,cond,atNode.symm⟩
 simp only[zEr,if_pos mem,le_refl]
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
attribute [local irreducible] Ndom
set_option maxHeartbeats 420000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" =>(algebraMap K L)
local notation (priority:=high) "X" =>Polynomial.X
private theorem uDMF (x:L) (a:L[X]) (an:a≠0) (m:a.rootMultiplicity x=1):
 a.eval x=0/\a.derivative.eval x≠0:=by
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
private theorem uAvO (x:L) (a b p:K[X]) (ha:(a.map jK).eval x=0)
 (hd:(a.map jK).derivative.eval x≠0)
 (eq:p^2=(a*b).derivative) (hp:(p.map jK).eval x=0):
 (b.map jK).eval x=0:=by
 have h:=congrArg (fun g:K[X] =>(g.map jK).eval x) eq
 rw[Polynomial.map_pow,<-derivative_map,Polynomial.map_mul,derivative_mul,eval_pow,hp,zero_pow (by decide),
    eval_add,eval_mul,eval_mul,ha,zero_mul,add_zero] at h
 exact (mul_eq_zero.mp h.symm).resolve_left hd
private theorem uCXD {n:TerminalPointNumbers} (p:TerminalPointRows .exterior n)
 (hr:2*n.terminalDenominator+n.finalSource=6)
 (hg:n.secondNumerator=8):n.wronskianOrder=6:=by
 have cn:=p.coprime_second
 have c:0<=n.firstCoefficient:=by simpa [TerminalSiteKind.lowAllowance] using p.uiX
 have d:=p.D_eq
 have e:=p.second_factor
 have f:=p.wronskian
 have s:=p.first_denominator_nonneg
 have a:=p.cross_low
 have b:=p.cross_upper_first
 omega
theorem uCdQ (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hk:ord x (ext A.terminalK)=7)
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))=6)
  (he:ord x (ext (A.terminalY B))=0)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (ha:ord x (ext (planeMap (D.gj 2)))=1):
  (¬ ∃ i:BinaryIRSProfile.Index,x=jK (BinaryIRSProfile.domain i))/\
  ((D.gj 2).map jK).eval x=0/\((D.gj 2).map jK).derivative.eval x≠0/\
  ((D.gj 1).map jK).eval x=0/\((D.gj 0).map jK).eval x=0:=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 have non:kind.isNode≠1:=by
  intro eq
  have hh:=pr.originY1 eq
  change ord x (ext (A.terminalY B))=(if 0<ord x (ext (planeMap (A.secondG B))) then 1 else 0) at hh
  clear*-hh he hg;omega
 cases atSite<;>try exact False.elim (non rfl)
 rename_i away
 have hq:ord x (ext (planeMap q))=6:=uCXD pr hr hg
 have qzero:(q.map jK).eval x=0:=by
  rw[ucj] at hq
  exact (rootMultiplicity_pos (map_ne_zero input.qn)).mp (by omega)
 have pzero:(p.map jK).eval x=0:=by
  have hdet:ord x (ext (udG p q r))=2*ord x (ext A.terminalK):=pr.det_eq
  have mn:ext (planeMap Ndom)≠0:=by
   apply (_root_.map_ne_zero _).mpr
   have nn:Ndom≠0:=fun h=>by have t:=ucP.udu;rw[h,natDegree_zero] at t;omega
   exact fun e=>nn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
  have kn:ext A.terminalK≠0:=(_root_.map_ne_zero _).mpr data.root_ne
  have dn:ext (udG p q r)≠0:=by rw[data.det,map_pow];exact pow_ne_zero _ kn
  let u:=p^2+q*r
  have eq:ext (planeMap u)=ext (udG p q r)*(ext (planeMap Ndom))^2:=by
   unfold u udG
   rw[map_div₀,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ mn)]
   simp only [map_add,map_pow,map_mul]
  have pos:0<ord x (ext (planeMap u)):=by
   rw[eq,ord_mul x dn (pow_ne_zero _ mn),ord_pow x mn,hdet,hk,usX x away]
   norm_num
  rw[ucj] at pos
  have up:0<(u.map jK).rootMultiplicity x:=by omega
  have un:u.map jK≠0:=fun z=>by rw[z,rootMultiplicity_zero] at up;omega
  have ev:(u.map jK).eval x=0:=(rootMultiplicity_pos un).mp up
  unfold u at ev
  rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,eval_add,eval_mul,eval_pow,qzero,zero_mul,add_zero] at ev
  exact sq_eq_zero_iff.mp ev
 rw[ucj] at ha
 obtain ⟨az,ad⟩:=uDMF x ((D.gj 2).map jK) (map_ne_zero D.ucc) (by exact_mod_cast ha)
 exact ⟨away,az,ad,uAvO x (D.gj 2) (D.gj 1) q az ad input.q2 qzero,uAvO x (D.gj 2) (D.gj 0) p az ad input.p2 pzero⟩
noncomputable def zlj (D:ubN) (x:L):ℤ:=
 if x∈uiU.spots D then 1 else 0
theorem uCdN (S:Finset L):
  ((∑ x∈S,zlj D x:ℤ):ℚ)<=terminalCoordinates A B r 25:=by
 unfold zlj
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈uiU.spots D)⊆uiU.spots D:=fun _ h =>(Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 change _<=((uiU.spots D).card:ℚ)
 exact_mod_cast le
theorem jBc (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hk:ord x (ext A.terminalK)=7)
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))=6)
  (he:ord x (ext (A.terminalY B))=0)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (ha:ord x (ext (planeMap (D.gj 2)))=1):1<=zlj D x:=by
 obtain ⟨away,az,ad,bz,cz⟩:=uCdQ data input x hk hr he hg ha
 have e:x∈uiU.spots D:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
    ((mem_roots (map_ne_zero D.ucc)).mpr az),away,ad,bz,cz⟩
 unfold zlj;rw[if_pos e]
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsOuterAt72
end
section
section ProofsTZThree66
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 9500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E:ℤ} {j:ℕ}
theorem uCHM (pol:g=0-> w<=0\/1 <= i\/2<= a) (src:g=0-> e=1-> i+v=0) (mid:Middle69 i v k r e w g a) (ft:Frame 3 1 i b v k r e w g a z u n D) (hf:HFlat g z u n (2*D)):
  0<=2177315864*k+640701636*r-545243405*e-768307114*w-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*(2*D)+814183704*(if 0<g then e else 0)+480526227*(g-g%16):=by
 obtain ⟨st,an,zn,gd0,zd4,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 norm_num at ord cs gd0 zd4
 unfold HFlat at hf
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1/\w=1):=fun p=>mz g0 p.1 p.2
  have pl:=pol g0
  have sc:=src g0
  rw[if_neg (by clear*-g0;omega: ¬0<g)]
  have h0:0<= i:=by clear*-ii;omega
  have h1:0<= i-b:=by clear*-bi;omega
  have h3:0<= v:=by clear*-vn;omega
  have h4:0<= 1-i-v:=by clear*-iv;omega
  have h6:0<= 1-e:=by clear*-eu;omega
  have h7:0<= r:=by clear*-rn;omega
  have h8:0<= k+i:=by clear*-ki;omega
  have h9:0<= 2*k-w-4*v+3*i-b:=by clear*-so;omega
  have h11:0<= r-e-2*((r-e)/2)/\0<= -(r-e-2*((r-e)/2)):=by clear*-er;omega
  have h15:0<= D+1:=by clear*-lo;omega
  have h16:0<= g/\0<= -(g):=by clear*-g0;omega
  have h17:0<= r+i-w:=by clear*-wi;omega
  have h18:0<= w\/0<= k+w:=by clear*-zero;omega
  have h19:0<= -v\/0<= r-2/\0<= -w:=by clear*-z3 iv ii;omega
  have h21:0<= 2*D+k-r+w\/0<= 2*D-k+r-w:=by clear*-zl;omega
  have h26:0<= g-16*(g/16)/\0<= 15+16*(g/16)-g:=by clear*-ii;omega
  have h28:0<= -e\/0<= -i-v:=by clear*-sc eu;omega
  by_contra! bad64
  have bad:0<= -1-(2177315864*k+640701636*r-545243405*e-768307114*w-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*(2*D)+814183704*0+480526227*(16*(g/16))):=by clear*-bad64;omega
  obtain hh0|hh0:=lt_or_ge (g/16) 0
  ·linarith only[h16,h26,hh0]
  ·obtain h21|h21:=h21
   ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 0
    ·linarith only[h11,h6,h7,hh2]
    ·obtain h19|h19:=h19
     ·linarith only[bad,h0,h1,h11,h16,h17,h19,h21,h7,h9,hh0,hh2]
     ·linarith only[bad,h0,h1,h16,h19,h21,h4,h6,h9,hh0]
   ·obtain h18|h18:=h18
    ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
     ·linarith only[h11,h6,h7,hh3]
     ·obtain hh4|hh4:=lt_or_ge e 1
      ·linarith only[bad,h1,h16,h18,h21,h8,h9,hh0,hh4]
      ·obtain hh5|hh5:=lt_or_ge D 0
       ·obtain h28|h28:=h28
        ·linarith only[h28,hh4]
        ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1
         ·linarith only[h11,h18,h21,h28,h3,h6,h8,hh5,hh7]
         ·linarith only[bad,h0,h1,h11,h15,h16,h18,h8,h9,hh0,hh4,hh7]
       ·linarith only[bad,h0,h1,h11,h16,h18,h8,h9,hh0,hh3,hh4,hh5]
    ·obtain hh3|hh3:=lt_or_ge ((r-e)/2) 0
     ·linarith only[h11,h6,h7,hh3]
     ·obtain hh4|hh4:=lt_or_ge e 1
      ·linarith only[bad,h0,h1,h16,h18,h21,h8,h9,hh0,hh4]
      ·obtain hh5|hh5:=lt_or_ge D 0
       ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 1
        ·linarith only[h11,h18,h21,h6,hh5,hh6]
        ·linarith only[bad,h0,h1,h11,h15,h16,h18,h8,h9,hh0,hh4,hh6]
       ·linarith only[bad,h0,h1,h11,h16,h18,h8,h9,hh0,hh3,hh4,hh5]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (by clear*-ge;omega:0<g)]
  have h0:0<= i:=by clear*-ii;omega
  have h1:0<= i-b:=by clear*-bi;omega
  have h2:0<= b:=by clear*-bn;omega
  have h3:0<= v:=by clear*-vn;omega
  have h4:0<= 1-i-v:=by clear*-iv;omega
  have h5:0<= e:=by clear*-en;omega
  have h6:0<= 1-e:=by clear*-eu;omega
  have h8:0<= k+i:=by clear*-ki;omega
  have h9:0<= 2*k-w-4*v+3*i-b:=by clear*-so;omega
  have h11:0<= r-e-2*((r-e)/2)/\0<= -(r-e-2*((r-e)/2)):=by clear*-er;omega
  have h12:0<= 2*u-z-k+r-w/\0<= -(2*u-z-k+r-w):=by clear*-ord zd4;omega
  have h13:0<= D+u-2*(u/2):=by clear*-lo;omega
  have h14:0<= u-2*(u/2)/\0<= 1-u+2*(u/2):=by clear*-ii;omega
  have h15:0<= D+1:=by clear*-lo;omega
  have h16:0<= g-8:=by clear*-ge gd0;omega
  have h17:0<= g-8*(g/8)/\0<= -(g-8*(g/8)):=by clear*-gd0;omega
  have h18:0<= z/\0<= -(z):=by clear*-zz;omega
  have h19:0<= e-v:=by clear*-ve iv ii en;omega
  have h20:0<= r-g:=by clear*-gr;omega
  have h21:0<= w+r-2*g\/0<= r+i-2*g:=by clear*-far;omega
  have h27:0<= g-16*(g/16)/\0<= 15+16*(g/16)-g:=by clear*-ii;omega
  by_contra! bad64
  have bad:0<= -1-(2177315864*k+640701636*r-545243405*e-768307114*w-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*(2*D)+814183704*e+480526227*(16*(g/16))):=by clear*-bad64;omega
  obtain h21|h21:=h21
  ·obtain hh1|hh1:=lt_or_ge (g/16) 0
   ·linarith only[h16,h27,hh1]
   ·obtain hh2|hh2:=lt_or_ge D 0
    ·obtain hh3|hh3:=lt_or_ge (u/2) 0
     ·obtain hh4|hh4:=lt_or_ge r 19
      ·obtain hh5|hh5:=lt_or_ge g 15
       ·obtain hh6|hh6:=lt_or_ge (g/8) 2
        ·obtain hh7|hh7:=lt_or_ge k 3
         ·linarith only[bad,h1,h15,h16,h21,h3,h5,h9,hh1,hh7]
         ·obtain hh8|hh8:=lt_or_ge r 11
          ·linarith only[h12,h14,h16,h18,h21,hh3,hh7,hh8]
          ·linarith only[bad,h0,h1,h15,h17,h19,h9,hh1,hh6,hh7,hh8]
        ·linarith only[h17,hh5,hh6]
       ·linarith only[bad,h12,h14,h15,h18,h21,h27,h3,h4,h5,h9,hh3,hh4,hh5]
      ·linarith only[bad,h0,h1,h15,h21,h27,h3,h5,h9,hh1,hh4]
     ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 9
      ·obtain hh5|hh5:=lt_or_ge k 7
       ·obtain hh6|hh6:=lt_or_ge (g/8) 2
        ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 5
         ·obtain hh8|hh8:=lt_or_ge k 4
          ·obtain hh9|hh9:=lt_or_ge i 1
           ·linarith only[h12,h13,h16,h18,h2,h21,h3,h9,hh2,hh3,hh8,hh9]
           ·obtain hh10|hh10:=lt_or_ge b 1
            ·linarith only[bad,h15,h20,h21,h3,h5,h9,hh1,hh10,hh9]
            ·obtain hh11|hh11:=lt_or_ge u 2
             ·obtain hh12|hh12:=lt_or_ge r 9
              ·linarith only[h12,h16,h18,h21,h3,h4,h9,hh10,hh11,hh12]
              ·linarith only[bad,h1,h11,h12,h13,h15,h17,h18,h3,h9,hh1,hh12,hh3,hh6,hh7,hh9]
             ·linarith only[h12,h16,h18,h20,h3,h4,h9,hh10,hh11,hh8]
          ·obtain hh9|hh9:=lt_or_ge r 9
           ·obtain hh11|hh11:=lt_or_ge (u/2) 1
            ·linarith only[h12,h14,h16,h18,h21,hh11,hh8,hh9]
            ·obtain hh13|hh13:=lt_or_ge k 5
             ·linarith only[bad,h1,h12,h13,h16,h18,h20,h3,h5,h9,hh1,hh11,hh13]
             ·obtain hh14|hh14:=lt_or_ge ((r-e)/2) 4
              ·linarith only[h11,h16,h20,h6,hh14]
              ·obtain hh15|hh15:=lt_or_ge (u/2) 2
               ·linarith only[bad,h0,h1,h11,h12,h14,h15,h18,h19,h20,hh1,hh13,hh14,hh15,hh9]
               ·linarith only[bad,h0,h1,h12,h13,h15,h18,h20,h3,h5,h9,hh1,hh15,hh9]
           ·obtain hh10|hh10:=lt_or_ge v 1
            ·obtain hh11|hh11:=lt_or_ge (u/2) 1
             ·linarith only[bad,h0,h1,h11,h12,h14,h15,h18,h21,h6,hh1,hh10,hh11,hh7,hh8]
             ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h3,h9,hh1,hh11,hh6,hh7,hh9]
            ·linarith only[bad,h0,h1,h15,h17,h19,h21,h9,hh1,hh10,hh6,hh9]
         ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h3,h5,h9,hh1,hh3,hh6,hh7]
        ·linarith only[bad,h1,h11,h15,h17,h21,h27,h3,h4,h9,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (g/8) 2
        ·linarith only[bad,h0,h1,h15,h17,h19,h20,h9,hh1,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (g/16) 1
         ·linarith only[h17,h27,hh7,hh8]
         ·linarith only[bad,h0,h1,h15,h20,h21,h3,h5,h9,hh8]
      ·obtain hh5|hh5:=lt_or_ge (g/16) 1
       ·linarith only[bad,h0,h1,h11,h12,h13,h15,h18,h27,h3,h5,h9,hh3,hh4,hh5]
       ·linarith only[bad,h0,h1,h15,h20,h21,h3,h5,h9,hh5]
    ·linarith only[bad,h0,h1,h20,h21,h3,h5,h9,hh1,hh2]
  ·obtain hh1|hh1:=lt_or_ge (g/16) 0
   ·linarith only[h16,h27,hh1]
   ·linarith only[bad,h1,h15,h16,h19,h21,h8,h9,hh1]
 ·rw[if_pos (by clear*-ge;omega:0<g)]
  have h0:0<= i:=by clear*-ii;omega
  have h1:0<= i-b:=by clear*-bi;omega
  have h2:0<= b:=by clear*-bn;omega
  have h3:0<= v:=by clear*-vn;omega
  have h4:0<= 1-i-v:=by clear*-iv;omega
  have h5:0<= e:=by clear*-en;omega
  have h6:0<= 1-e:=by clear*-eu;omega
  have h7:0<= r:=by clear*-rn;omega
  have h8:0<= k+i:=by clear*-ki;omega
  have h9:0<= 2*k-w-4*v+3*i-b:=by clear*-so;omega
  have h10:0<= a:=by clear*-an;omega
  have h11:0<= r-e-2*((r-e)/2)/\0<= -(r-e-2*((r-e)/2)):=by clear*-er;omega
  have h16:0<= g-8:=by clear*-ge gd0;omega
  have h17:0<= g-8*(g/8)/\0<= -(g-8*(g/8)):=by clear*-gd0;omega
  have h19:0<= e-v:=by clear*-ve iv ii en;omega
  have h20:0<= k-r+w/\0<= -(k-r+w):=by clear*-kn;omega
  have h24:0<= 2*n-a-2*g+w+r\/0<= 4*n-2*g+r+i:=by clear*-nv0;omega
  have h25:0<= r+i-g+2*D:=by clear*-lg;omega
  have h26:0<= D:=by clear*-lo un;omega
  have h29:0<= g-16*(g/16)/\0<= 15+16*(g/16)-g:=by clear*-ii;omega
  have h30:0<= g-9\/0<= D-2:=by clear*-hf zz un np ge gd0;omega
  have h31:0<= g-9\/0<= 3-n\/0<= D-6:=by clear*-hf zz un np ge gd0;omega
  by_contra! bad64
  have bad:0<= -1-(2177315864*k+640701636*r-545243405*e-768307114*w-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*(2*D)+814183704*e+480526227*(16*(g/16))):=by clear*-bad64;omega
  obtain h24|h24:=h24
  ·obtain h31|h31|h31:=h31
   ·obtain hh2|hh2:=lt_or_ge (g/8) 2
    ·linarith only[h17,h31,hh2]
    ·obtain hh3|hh3:=lt_or_ge (g/16) 1
     ·linarith only[h17,h29,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge g 25
      ·linarith only[bad,h0,h1,h20,h25,h5,h7,h8,h9,hh3,hh4]
      ·obtain hh5|hh5:=lt_or_ge (g/8) 4
       ·linarith only[h17,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge (g/16) 2
        ·linarith only[h17,h29,hh5,hh6]
        ·linarith only[bad,h0,h1,h20,h25,h29,h5,h7,h8,h9,hh6]
   ·obtain hh2|hh2:=lt_or_ge (g/16) 0
    ·linarith only[h16,h29,hh2]
    ·obtain h30|h30:=h30
     ·obtain hh4|hh4:=lt_or_ge (g/8) 2
      ·linarith only[h17,h30,hh4]
      ·obtain hh6|hh6:=lt_or_ge (g/16) 1
       ·linarith only[h17,h29,hh4,hh6]
       ·linarith only[bad,h0,h1,h10,h20,h24,h25,h29,h3,h31,h5,h9,hh6]
     ·linarith only[bad,h0,h1,h10,h16,h20,h24,h3,h30,h31,h5,h9,hh2]
   ·obtain hh2|hh2:=lt_or_ge (g/16) 0
    ·linarith only[h16,h29,hh2]
    ·obtain hh3|hh3:=lt_or_ge g 9
     ·linarith only[bad,h0,h1,h19,h31,h7,h8,h9,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge (g/8) 2
      ·linarith only[h17,hh3,hh4]
      ·obtain hh5|hh5:=lt_or_ge (g/16) 1
       ·linarith only[h17,h29,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge g 25
        ·linarith only[bad,h0,h1,h20,h25,h5,h7,h8,h9,hh5,hh6]
        ·obtain hh7|hh7:=lt_or_ge (g/8) 4
         ·linarith only[h17,hh6,hh7]
         ·obtain hh8|hh8:=lt_or_ge (g/16) 2
          ·linarith only[h17,h29,hh7,hh8]
          ·linarith only[bad,h0,h1,h20,h25,h29,h5,h7,h8,h9,hh8]
  ·obtain h31|h31|h31:=h31
   ·obtain hh2|hh2:=lt_or_ge (g/8) 2
    ·linarith only[h17,h31,hh2]
    ·obtain hh3|hh3:=lt_or_ge (g/16) 1
     ·linarith only[h17,h29,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge g 25
      ·linarith only[bad,h0,h1,h20,h25,h5,h7,h8,h9,hh3,hh4]
      ·obtain hh5|hh5:=lt_or_ge (g/8) 4
       ·linarith only[h17,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge (g/16) 2
        ·linarith only[h17,h29,hh5,hh6]
        ·linarith only[bad,h0,h1,h20,h25,h29,h5,h7,h8,h9,hh6]
   ·obtain hh2|hh2:=lt_or_ge (g/16) 0
    ·linarith only[h16,h29,hh2]
    ·obtain hh3|hh3:=lt_or_ge k 1
     ·linarith only[bad,h16,h20,h24,h25,h3,h31,h4,h5,h9,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge r 4
      ·linarith only[bad,h1,h16,h19,h20,h24,h25,h31,h4,hh2,hh3,hh4]
      ·obtain hh5|hh5:=lt_or_ge ((r-e)/2) 2
       ·linarith only[h11,h6,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge k 2
        ·obtain hh7|hh7:=lt_or_ge i 1
         ·linarith only[h2,h20,h3,h9,hh4,hh6,hh7]
         ·obtain hh9|hh9:=lt_or_ge b 1
          ·linarith only[bad,h20,h24,h25,h3,h31,h5,h9,hh2,hh3,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (g/8) 2
           ·obtain h30|h30:=h30
            ·linarith only[h17,h30,hh10]
            ·linarith only[bad,h1,h17,h19,h20,h30,h4,h9,hh10,hh2,hh3,hh7]
           ·linarith only[h17,h20,h24,h3,h31,h4,h9,hh10,hh6,hh9]
        ·obtain hh7|hh7:=lt_or_ge r 5
         ·linarith only[bad,h0,h1,h11,h19,h20,h24,h25,h31,hh2,hh5,hh6,hh7]
         ·obtain h30|h30:=h30
          ·obtain hh10|hh10:=lt_or_ge (g/8) 2
           ·linarith only[h17,h30,hh10]
           ·linarith only[bad,h1,h17,h20,h24,h26,h29,h3,h31,h5,h9,hh10]
          ·obtain hh10|hh10:=lt_or_ge (g/8) 2
           ·obtain hh11|hh11:=lt_or_ge v 1
            ·linarith only[bad,h0,h1,h17,h19,h20,h30,h9,hh10,hh11,hh2,hh6]
            ·linarith only[bad,h0,h1,h17,h19,h20,h30,h9,hh10,hh11,hh2,hh7]
           ·linarith only[bad,h1,h17,h20,h24,h29,h3,h30,h31,h5,h9,hh10]
   ·obtain hh2|hh2:=lt_or_ge (g/16) 0
    ·linarith only[h16,h29,hh2]
    ·obtain hh3|hh3:=lt_or_ge g 9
     ·linarith only[bad,h0,h1,h19,h31,h7,h8,h9,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge (g/8) 2
      ·linarith only[h17,hh3,hh4]
      ·obtain hh5|hh5:=lt_or_ge (g/16) 1
       ·linarith only[h17,h29,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge g 25
        ·linarith only[bad,h0,h1,h20,h25,h5,h7,h8,h9,hh5,hh6]
        ·obtain hh7|hh7:=lt_or_ge (g/8) 4
         ·linarith only[h17,hh6,hh7]
         ·obtain hh8|hh8:=lt_or_ge (g/16) 2
          ·linarith only[h17,h29,hh7,hh8]
          ·linarith only[bad,h0,h1,h20,h25,h29,h5,h7,h8,h9,hh8]
 ·rw[if_pos (by clear*-ge;omega:0<g)]
  have h0:0<= i:=by clear*-ii;omega
  have h1:0<= i-b:=by clear*-bi;omega
  have h2:0<= b:=by clear*-bn;omega
  have h3:0<= v:=by clear*-vn;omega
  have h4:0<= 1-i-v:=by clear*-iv;omega
  have h5:0<= e:=by clear*-en;omega
  have h6:0<= 1-e:=by clear*-eu;omega
  have h9:0<= 2*k-w-4*v+3*i-b:=by clear*-so;omega
  have h10:0<= a:=by clear*-an;omega
  have h11:0<= r-e-2*((r-e)/2)/\0<= -(r-e-2*((r-e)/2)):=by clear*-er;omega
  have h12:0<= 2*u-z-k+r-w/\0<= -(2*u-z-k+r-w):=by clear*-ord zd4;omega
  have h13:0<= D+u-2*(u/2):=by clear*-lo;omega
  have h14:0<= u-2*(u/2)/\0<= 1-u+2*(u/2):=by clear*-ii;omega
  have h15:0<= D+1:=by clear*-lo;omega
  have h16:0<= g-8:=by clear*-ge gd0;omega
  have h17:0<= g-8*(g/8)/\0<= -(g-8*(g/8)):=by clear*-gd0;omega
  have h18:0<= z/\0<= -(z):=by clear*-zz;omega
  have h19:0<= e-v:=by clear*-ve iv ii en;omega
  have h20:0<= w-2*g-a+r/\0<= -(w-2*g-a+r):=by clear*-wm;omega
  have h21:0<= 2*r+i-4*v-w:=by clear*-wv;omega
  have h22:0<= 4*g+4*r-2*e+5*i+2-5*w:=by clear*-wp;omega
  have h23:0<= -v\/0<= a-1/\0<= 1-a:=by clear*-va iv ii;omega
  have h26:0<= g-16*(g/16)/\0<= 15+16*(g/16)-g:=by clear*-ii;omega
  by_contra! bad64
  have bad:0<= -1-(2177315864*k+640701636*r-545243405*e-768307114*w-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*(2*D)+814183704*e+480526227*(16*(g/16))):=by clear*-bad64;omega
  obtain hh0|hh0:=lt_or_ge (g/16) 0
  ·linarith only[h16,h26,hh0]
  ·obtain hh1|hh1:=lt_or_ge (u/2) 0
   ·obtain hh2|hh2:=lt_or_ge r 19
    ·obtain hh3|hh3:=lt_or_ge k 6
     ·obtain hh4|hh4:=lt_or_ge g 14
      ·obtain hh5|hh5:=lt_or_ge (g/8) 2
       ·obtain hh6|hh6:=lt_or_ge k 3
        ·linarith only[bad,h1,h10,h15,h16,h20,h3,h5,h9,hh0,hh6]
        ·obtain h23|h23:=h23
         ·linarith only[bad,h0,h1,h12,h14,h15,h17,h18,h19,h23,h9,hh0,hh1,hh5,hh6]
         ·linarith only[bad,h0,h1,h12,h14,h15,h16,h18,h20,h23,h3,h5,h9,hh0,hh1]
       ·linarith only[h17,hh4,hh5]
      ·linarith only[bad,h1,h10,h15,h20,h3,h5,h9,hh0,hh3,hh4]
     ·linarith only[bad,h0,h1,h10,h12,h14,h15,h18,h19,h20,h9,hh0,hh1,hh2,hh3]
    ·linarith only[bad,h0,h1,h10,h15,h20,h26,h3,h5,h9,hh0,hh2]
   ·obtain hh2|hh2:=lt_or_ge u 1
    ·linarith only[bad,h0,h1,h10,h12,h13,h16,h18,h20,h3,h5,h9,hh0,hh1,hh2]
    ·obtain hh3|hh3:=lt_or_ge D 0
     ·obtain hh4|hh4:=lt_or_ge ((r-e)/2) 9
      ·obtain hh5|hh5:=lt_or_ge (g/8) 2
       ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 5
        ·obtain hh7|hh7:=lt_or_ge r 9
         ·obtain hh8|hh8:=lt_or_ge u 2
          ·linarith only[bad,h10,h12,h15,h16,h18,h20,h3,h4,h5,h9,hh0,hh7,hh8]
          ·obtain hh9|hh9:=lt_or_ge (u/2) 1
           ·linarith only[h14,hh8,hh9]
           ·obtain h23|h23:=h23
            ·obtain hh12|hh12:=lt_or_ge k 4
             ·linarith only[bad,h10,h12,h13,h16,h18,h20,h3,h4,h5,h9,hh0,hh12,hh3,hh9]
             ·obtain hh13|hh13:=lt_or_ge ((r-e)/2) 4
              ·obtain hh14|hh14:=lt_or_ge i 1
               ·obtain hh15|hh15:=lt_or_ge u 4
                ·linarith only[h10,h11,h12,h16,h18,h2,h20,h3,h6,h9,hh13,hh14,hh15]
                ·obtain hh16|hh16:=lt_or_ge (u/2) 2
                 ·linarith only[h14,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge r 6
                  ·linarith only[h10,h16,h20,h21,h3,hh14,hh17]
                  ·obtain hh18|hh18:=lt_or_ge k 6
                   ·linarith only[h12,h13,h18,h2,h3,h9,hh14,hh16,hh17,hh18,hh3]
                   ·obtain hh19|hh19:=lt_or_ge (u/2) 3
                    ·linarith only[bad,h0,h1,h10,h11,h12,h14,h15,h17,h18,h20,h23,hh0,hh13,hh18,hh19,hh5]
                    ·linarith only[bad,h1,h11,h12,h13,h17,h18,h19,h21,h22,hh0,hh13,hh14,hh19,hh3,hh5]
               ·obtain hh15|hh15:=lt_or_ge w 10
                ·linarith only[bad,h1,h10,h11,h15,h16,h20,h23,hh0,hh12,hh13,hh14,hh15]
                ·obtain hh16|hh16:=lt_or_ge b 1
                 ·linarith only[bad,h10,h15,h17,h20,h21,h3,h5,h9,hh0,hh14,hh16,hh5]
                 ·obtain hh17|hh17:=lt_or_ge k 6
                  ·obtain hh18|hh18:=lt_or_ge u 6
                   ·obtain hh19|hh19:=lt_or_ge r 6
                    ·linarith only[h10,h12,h16,h18,h20,h3,h4,h9,hh16,hh18,hh19]
                    ·obtain hh21|hh21:=lt_or_ge a 3
                     ·obtain hh22|hh22:=lt_or_ge w 12
                      ·obtain hh23|hh23:=lt_or_ge (u/2) 2
                       ·linarith only[h11,h12,h14,h18,h6,hh12,hh13,hh15,hh23]
                       ·linarith only[bad,h1,h12,h13,h17,h18,h19,h23,hh0,hh14,hh19,hh22,hh23,hh3,hh5]
                      ·linarith only[h12,h17,h18,h20,h3,h4,h9,hh16,hh18,hh21,hh22,hh5]
                     ·linarith only[bad,h1,h11,h12,h15,h16,h18,h20,h3,h9,hh0,hh13,hh14,hh18,hh21]
                   ·linarith only[h12,h18,h21,h3,h4,h9,hh16,hh17,hh18]
                  ·linarith only[bad,h1,h15,h17,h19,h21,h22,h23,hh0,hh14,hh17,hh5]
              ·obtain hh14|hh14:=lt_or_ge i 1
               ·obtain hh15|hh15:=lt_or_ge k 5
                ·linarith only[h11,h12,h13,h18,h2,h3,h5,h9,hh13,hh14,hh15,hh3,hh9]
                ·obtain hh16|hh16:=lt_or_ge (u/2) 2
                 ·linarith only[bad,h0,h1,h12,h14,h15,h17,h18,h19,h23,hh0,hh15,hh16,hh5,hh7]
                 ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h3,h5,h9,hh0,hh13,hh16,hh5]
               ·linarith only[bad,h1,h11,h15,h17,h19,h5,h9,hh0,hh12,hh13,hh14,hh5]
            ·obtain hh12|hh12:=lt_or_ge v 1
             ·obtain hh13|hh13:=lt_or_ge w 10
              ·linarith only[bad,h0,h1,h12,h13,h16,h18,h19,h20,h23,hh0,hh12,hh13,hh3,hh9]
              ·obtain hh14|hh14:=lt_or_ge r 6
               ·linarith only[h16,h20,h21,h23,h3,h4,hh14]
               ·obtain hh16|hh16:=lt_or_ge k 7
                ·obtain hh17|hh17:=lt_or_ge u 6
                 ·obtain hh18|hh18:=lt_or_ge (u/2) 2
                  ·linarith only[bad,h12,h14,h15,h17,h18,h20,h23,h3,h4,h5,h9,hh0,hh13,hh18,hh5]
                  ·obtain hh19|hh19:=lt_or_ge i 1
                   ·obtain hh20|hh20:=lt_or_ge r 7
                    ·linarith only[h12,h16,h18,h2,h20,h23,h3,h9,hh17,hh19,hh20]
                    ·linarith only[h12,h13,h17,h18,h20,h23,hh16,hh18,hh20,hh3,hh5]
                   ·linarith only[bad,h1,h12,h13,h17,h18,h19,h20,h23,hh0,hh12,hh14,hh18,hh19,hh3,hh5]
                 ·linarith only[h12,h17,h18,h20,h23,hh14,hh16,hh17,hh5]
                ·linarith only[bad,h0,h1,h15,h17,h19,h20,h23,hh0,hh12,hh14,hh16,hh5]
             ·linarith only[bad,h0,h1,h15,h17,h19,h20,h21,h23,h9,hh0,hh12,hh5]
         ·obtain hh8|hh8:=lt_or_ge v 1
          ·obtain hh10|hh10:=lt_or_ge k 4
           ·linarith only[bad,h1,h11,h12,h15,h17,h18,h3,h9,hh0,hh10,hh2,hh5,hh6,hh7]
           ·obtain hh11|hh11:=lt_or_ge (u/2) 1
            ·linarith only[bad,h0,h1,h10,h11,h12,h14,h15,h17,h18,h20,hh0,hh10,hh11,hh5,hh6,hh8]
            ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h3,h9,hh0,hh11,hh5,hh6,hh7]
          ·linarith only[bad,h0,h1,h10,h15,h17,h19,h20,h9,hh0,hh5,hh7,hh8]
        ·linarith only[bad,h0,h1,h11,h12,h15,h17,h18,h3,h5,h9,hh0,hh2,hh5,hh6]
       ·obtain hh6|hh6:=lt_or_ge (g/16) 1
        ·linarith only[h17,h26,hh5,hh6]
        ·linarith only[bad,h0,h1,h10,h11,h15,h20,h22,h3,h5,h9,hh4,hh6]
      ·obtain hh5|hh5:=lt_or_ge (g/16) 1
       ·linarith only[bad,h0,h1,h11,h12,h15,h18,h26,h3,h5,h9,hh2,hh4,hh5]
       ·linarith only[bad,h0,h1,h10,h15,h20,h22,h26,h3,h5,h9,hh5]
     ·obtain hh4|hh4:=lt_or_ge r 15
      ·obtain hh5|hh5:=lt_or_ge u 4
       ·obtain hh6|hh6:=lt_or_ge r 12
        ·obtain hh8|hh8:=lt_or_ge u 3
         ·linarith only[bad,h0,h1,h10,h12,h16,h18,h20,h3,h5,h9,hh0,hh3,hh8]
         ·obtain hh9|hh9:=lt_or_ge i 1
          ·obtain hh10|hh10:=lt_or_ge k 5
           ·linarith only[h10,h12,h16,h18,h2,h20,h3,h9,hh10,hh8,hh9]
           ·obtain hh11|hh11:=lt_or_ge (g/8) 2
            ·linarith only[bad,h0,h1,h10,h12,h17,h18,h19,h20,h9,hh0,hh10,hh11,hh3,hh5]
            ·linarith only[h10,h12,h17,h18,h2,h20,h3,h9,hh11,hh5,hh6,hh9]
          ·linarith only[bad,h1,h10,h12,h16,h18,h20,h3,h5,h9,hh0,hh3,hh5,hh9]
        ·linarith only[bad,h0,h1,h10,h12,h18,h20,h3,h5,h9,hh0,hh3,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge g 15
        ·obtain hh8|hh8:=lt_or_ge (g/8) 2
         ·obtain hh9|hh9:=lt_or_ge k 5
          ·linarith only[bad,h1,h10,h16,h20,h3,h5,h9,hh0,hh3,hh9]
          ·obtain hh10|hh10:=lt_or_ge v 1
           ·obtain hh11|hh11:=lt_or_ge r 7
            ·obtain hh12|hh12:=lt_or_ge u 5
             ·linarith only[h10,h12,h16,h18,h20,hh11,hh12,hh9]
             ·obtain hh13|hh13:=lt_or_ge i 1
              ·obtain hh14|hh14:=lt_or_ge k 6
               ·linarith only[h10,h12,h16,h18,h2,h20,h3,h9,hh12,hh13,hh14]
               ·linarith only[bad,h0,h1,h17,h19,h21,h22,hh0,hh10,hh14,hh3,hh8]
              ·linarith only[bad,h1,h17,h19,h21,h9,hh0,hh13,hh3,hh8,hh9]
            ·linarith only[bad,h0,h1,h12,h17,h18,h5,h9,hh0,hh11,hh3,hh5,hh8,hh9]
           ·linarith only[bad,h0,h1,h10,h17,h19,h20,h21,h9,hh0,hh10,hh3,hh8]
         ·linarith only[h17,hh7,hh8]
        ·obtain hh8|hh8:=lt_or_ge (g/8) 2
         ·linarith only[h17,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (g/16) 1
          ·linarith only[h17,h26,hh8,hh9]
          ·linarith only[bad,h0,h1,h10,h20,h22,h3,h5,h9,hh3,hh4,hh9]
      ·linarith only[bad,h0,h1,h10,h20,h26,h3,h5,h9,hh0,hh3,hh4]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZThree66
end
section
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev zG1:_F:=(_p (_s (_n (-1)) (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 2098 _v1) (_m 1902 _v2)) (_m 4000 _v8)) (_m 926 _v3)) (_m 1123 _v7)) (_m 6344 _v4)) (_m 1384 _v6)) (_m 4680 _v5)) (_m 538 (_m 2 _v0))) (_m 1560 _v9))))
private abbrev zGI:_F:=(_p (_s (_s _v2 _v8) (_m 2 _v10)))
private abbrev zHf:_F:=(_p (_g (_s (_s _v2 _v8) (_m 2 _v10))))
private abbrev zHl:_F:=(_p (_s (_s (_n 1) _v4) _v5))
private abbrev zHc:_F:=(_p (_s (_a (_s (_s (_m 2 _v1) _v3) (_m 4 _v5)) (_m 3 _v4)) _v6))
private abbrev zZt:_F:=(_p (_g (_s _v7 (_m 8 _v12))))
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E:ℤ} {j:ℕ}
theorem uCHJ (spill:2*w<=r+2*i\/w+e<=r+g+i) (mid:Middle69 i v k r e w g a)
 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y)
 (adj:g=0-> u%4=3-> -1<=y):
  0<=2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y:=by
 obtain ⟨st,an,zn,gd0,zd4,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd0 zd4
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1/\w=1):=fun p=>mz g0 p.1 p.2
  have hu0:=h0z g0
  have hu3:=adj g0
  have h0:0<= i:=by clear*-ii;omega
  have h1:0<= i-b:=by clear*-bi;omega
  have h2:0<= b:=by clear*-bn;omega
  have h3:0<= v:=by clear*-vn;omega
  have h4:0<= 1-i-v:=by clear*-iv;omega
  have h6:0<= 1-e:=by clear*-eu;omega
  have h7:0<= r:=by clear*-rn;omega
  have h8:0<= k+i:=by clear*-ki;omega
  have h9:0<= 2*k-w-4*v+3*i-b:=by clear*-so;omega
  have h10:0<= a:=by clear*-an;omega
  have h11:0<= r-e-2*((r-e)/2)/\0<= -(r-e-2*((r-e)/2)):=by clear*-er;omega
  have h12:0<= 2*(u-z/2)-k+r-w/\0<= -(2*(u-z/2)-k+r-w):=by clear*-ord zd4;omega
  have h15:0<= D+1:=by clear*-lo;omega
  have h16:0<= g/\0<= -(g):=by clear*-g0;omega
  have h17:0<= r+i-w:=by clear*-wi;omega
  have h18:0<= w\/0<= k+w:=by clear*-zero;omega
  have h19:0<= -v\/0<= r-2/\0<= -w:=by clear*-z3 iv ii;omega
  have h21:0<= 2*D+k-r+w\/0<= 2*D-k+r-w:=by clear*-zl;omega
  have h22:0<= -v\/0<= k-1+2*w/\0<= 1-2*w-k\/0<= 2*k-2-r+2*w:=by clear*-mt iv ii;omega
  have h23:0<= -r\/0<= r-2\/0<= -w\/0<= w-2:=by clear*-avoid;omega
  have h24:0<= k-a-2*g+2*w\/0<= 2*k-r+2*w:=by clear*-ms;omega
  have h27:0<= y+2:=by clear*-hl;omega
  have h28:0<= (u-z/2)-4*((u-z/2)/4)/\0<= 3-(u-z/2)+4*((u-z/2)/4):=by clear*-ii;omega
  have h30:0<= (u-z/2)-4*((u-z/2)/4)-1\/0<= y:=by clear*-hu0 zd4;omega
  have h31:0<= r+2*i-2*w\/0<= r+i-w-e:=by clear*-spill g0;omega
  have h32:0<= 4*((u-z/2)/4)-(u-z/2)+2\/0<= y+1:=by clear*-hu3 zd4;omega
  have h33:0<= k-r+w-1\/0<= -1-k+r-w\/0<= y:=by clear*-hu0 zd4 ord;omega
  by_contra! bad64
  have bad:0<= -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear*-bad64;omega
  exact _go 20 (_B 8 (_B 4 (_B 2 (_B 1 (_L D) (_L k)) (_B 3 (_L r) (_L w))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L b) (_L g)))) (_B 12 (_B 10 (_B 9 (_L e) (_L y)) (_B 11 (_L ((r-e)/2)) (_L a))) (_B 14 (_B 13 (_L (0:ℤ)) (_L u)) (_B 15 (_L (z/2)) (_L ((u-z/2)/4)))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L zG1) (_L (_p _v4))) (_B 3 (_L (_p (_s _v4 _v6))) (_B 4 (_L (_p _v11)) (_L zGI)))) (_B 7 (_B 6 (_L zHf) (_L (_p (_s (_a (_s (_m 2 (_s _v13 _v14)) _v1) _v2) _v3)))) (_B 8 (_L (_p (_g (_s (_a (_s (_m 2 (_s _v13 _v14)) _v1) _v2) _v3)))) (_B 9 (_L (_p (_a _v0 (_n 1)))) (_L (_p _v7)))))) (_B 15 (_B 12 (_B 11 (_L (_p (_g _v7))) (_L (_p (_s (_a _v2 _v4) _v3)))) (_B 13 (_L (_al (_p _v3) (_p (_a _v1 _v3)))) (_B 14 (_L (_al (_p (_g _v5)) (_bo (_p (_s _v2 (_n 2))) (_p (_g _v3))))) (_L (_p _v6))))) (_B 17 (_B 16 (_L (_al (_p (_a (_s (_a (_m 2 _v0) _v1) _v2) _v3)) (_p (_s (_a (_s (_m 2 _v0) _v1) _v2) _v3)))) (_L (_al (_p (_g _v5)) (_al (_bo (_p (_a (_s _v1 (_n 1)) (_m 2 _v3))) (_p (_s (_s (_n 1) (_m 2 _v3)) _v1))) (_p (_a (_s (_s (_m 2 _v1) (_n 2)) _v2) (_m 2 _v3))))))) (_B 18 (_L (_al (_p (_g _v2)) (_al (_p (_s _v2 (_n 2))) (_al (_p (_g _v3)) (_p (_s _v3 (_n 2))))))) (_B 19 (_L (_al (_p (_a (_s (_s _v1 _v11) (_m 2 _v7)) (_m 2 _v3))) (_p (_a (_s (_m 2 _v1) _v2) (_m 2 _v3))))) (_L (_p (_a _v9 (_n 2))))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_p (_s (_s _v13 _v14) (_m 4 _v15)))) (_L (_p (_a (_s (_n 3) (_s _v13 _v14)) (_m 4 _v15))))) (_B 23 (_L (_p _v5)) (_B 24 (_L (_al (_p (_s (_s (_s _v13 _v14) (_m 4 _v15)) (_n 1))) (_p _v9))) (_L (_al (_p (_s (_a _v2 (_m 2 _v4)) (_m 2 _v3))) (_p (_s (_s (_a _v2 _v4) _v3) _v8))))))) (_B 27 (_B 26 (_L (_al (_p (_a (_s (_m 4 _v15) (_s _v13 _v14)) (_n 2))) (_p (_a _v9 (_n 1))))) (_L (_al (_p (_s (_a (_s _v1 _v2) _v3) (_n 1))) (_al (_p (_s (_a (_s (_n (-1)) _v1) _v2) _v3)) (_p _v9))))) (_B 28 (_L zHl) (_B 29 (_L (_p (_s (_n 1) _v8))) (_L (_p _v2)))))) (_B 35 (_B 32 (_B 31 (_L (_p (_a _v1 _v4))) (_L zHc)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0)))) (_B 37 (_B 36 (_L _0) (_L _0)) (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))))))) (_C 10 (-1) (_V 4 0x220011d011c0105) (_C 2 0 (_J 23 (_C 15 (-1) (_J 12 (_V 8 0x8220121011e011b01160215010c0106) (_V 5 0x82201210215010c0106)) (_J 13 (_V 14 0x106402a20bd00a847d002a010640a5c186029312480a342f4028b04630a2810d028808320a1c3e8028405680a081e402810100) (_Z 13 33))) (_J 15 (_J 13 (_V 12 0x23102a11f400a800c3029f06180a5c086828f06180a340ab028b04630a283e80284025c0a082a702810100) (_Z 13 33)) (_J 13 (_V 12 0x29302a11f400a80061029f07440a781860297021a0a3c30e028d04630a283e8028403e40a0824502810100) (_Z 13 33)))) (_E (_s _v13 _v14) (-1) (_J 12 (_C 15 (-1) (_J 13 (_J 18 (_C 2 1 (_V 9 0x2240422011e011b01160112020902060103) (_C 10 0 (_V 4 0x2250124011c0105) (_J 25 (_C 10 1 (_V 15 0xc1300a8c85c02a605680a7c224029e20580a70c13029903580a5818602930cf80a48563428904340a20609828610b80a1433e02830100) (_V 12 0xedc0a98106429f08320a70186029301e40a35ec30118c28a04340a201db8284014f0a082cb82810100)) (_E (_s _v13 _v14) (-2) (_V 13 0x1db80a98249029f08950a787d0029c0c300a64118c29207fe0a3021a02880edc0a18118c28301ac0a082f8c2810200) (_C 1 0 (_V 13 0x48700a949ba02a71bdc0a98632029f0aa80a7049202992c480a58224028e0d290a2832702880dee0a1c90e02840300) (_V 13 0x7a00a941cf02a20bd00a9c2f4029c06180a64492028d04630a2810d0288039e0a180f4028405680a084d802810100)))))) (_J 25 (_V 13 0x79700a8c0fc029f0fa00a70797029906180a4c1f0029202880a34118c28a04340a203cb828601780a082e002810100) (_V 12 0x79702a203f00a7c3e8029c06180a641f0029202880a34118c28a04340a203cb828601780a082e002810100))) (_C 10 0 (_V 4 0x225011c010d0105) (_J 25 (_C 10 1 (_V 14 0x7800a9965c02a304920a7c28f029e13600a70597029906180a4c308828c04630a2810d02880b2e0a180f00285d6020100) (_V 14 0x33e02a607900a8c124829f09240a70079029906180a4c079828c04630a2810d0288f206067c0a13580828f02810100)) (_E (_s _v13 _v14) (-2) (_V 12 0xedc0a98124829f067c0a783e8029c06180a64218828c04630a2810d0288076e0a1b58080f002810100) (_C 5 0 (_V 12 0x41902a61f400a9449202a706180a642f402a404630a2810d028808320a1c3e8028405680a084d802810100) (_V 12 0x3b702a20cf80a9c1f4029f0fa00a70186029902680a382e8028c04630a2810d0288076e0a1805602810100)))))) (_V 3 0x42301220114)) (_C 15 (-1) (_C 10 0 (_V 6 0x2240222011c010c01060105) (_C 5 0 (_J 25 (_C 10 1 (_V 7 0x2260823011c0219010c01060105) (_V 12 0xedc0a980a202a503f00a7c20c829c06180a4d4830118c28a04340a201db828401780a082e002810100)) (_E (_s _v13 _v14) (-2) (_V 12 0x3b702a602880a940fc029f0fa00a70186029907c00a30118c28a04340a201db828601780a082e002810100) (_C 1 0 (_V 13 0x1bdc0a9921c02a426e80a9c632029f0aa80a7049202992c480a58224028e0d290a2832702880dee0a1c90e02840300) (_V 13 0x12480a941e802a4073c0a882f402a70bd00a70186029904630a2810d0288039e0a180f4028405680a084d802810100)))) (_J 16 (_Z 16 37) (_J 16 (_C 3 (-1) (_V 12 0x6dc02a70edc0a883e8029c12480a6c18602930fa00a40118c28a04340a201db828605680a0896a02810100) (_V 6 0x5270725011f031b0226010e)) (_V 12 0x79702a203f00a7c3e8029c02880a6c186029307c00a40118c28a04340a203cb828601780a0838202810100))))) (_V 3 0x42301220114))) (_J 13 (_J 24 (_C 4 0 (_C 1 0 (_V 6 0x22402230422012101180207) (_J 17 (_Z 17 33) (_J 17 (_C 10 0 (_V 4 0x225011c01110105) (_J 15 (_V 13 0x13700a9430c02a205e80a7017a029806180a4c086828f12480a34118c28a06180a1c26e028405680a081e402810100) (_V 13 0x13700a9452602a205e80a7017a029806180a4c086828f12480a34118c28a0a4c0a1c26e028405680a081e402810100))) (_J 17 (_J 23 (_C 15 (-1) (_V 3 0x42501220115) (_V 13 0x41900a943e802a10fa00a70419029706180a4c2f4029112480a34118c28a04340a2020c828705680a084d802810100)) (_J 15 (_V 11 0x6180a9026202a10fa00a70186029705b80a44086828f12480a34118c28a05680a084d802810100) (_V 11 0xa4c0a9015502a10fa00a70186029701840a44086828f12480a34118c28a05680a084d802810100))) (_V 12 0x2f802a310640a883e8029c0fa00a60186029313700a44492028d04630a2810d028808320a1c15a02820100))))) (_C 1 (-1) (_V 7 0x22404220121021b011802160207) (_J 23 (_C 15 (-1) (_V 3 0x42501220115) (_V 13 0x41900a941e402a309b80a843e8029c05e80a60419029706180a4c492028d04630a2810d028808320a1c15a02820100)) (_V 11 0x8320a903f082a3059f0a843e8029c01cf0a60186029712480a34118c28a04340a2015a02820100)))) (_J 26 (_E (_s _v13 _v14) 0 (_V 3 0x223011a0106) (_V 12 0x41902a303d00a840f4029c0bd00a60186029312480a34118c28a04340a2020c828705680a081e402810100)) (_J 26 (_V 3 0x222011a0107) (_J 15 (_V 12 0x30c02a203d00a840f4029c06180a682f40298021a0a3c492028d04630a28186028705680a081e402810100) (_V 12 0x52602a203d00a840f4029c06180a682f40298021a0a3c492028d04630a28293028705680a081e402810100))))) (_C 10 0 (_V 4 0x224011c010d0105) (_J 15 (_V 12 0x7d002a40c300a88492029b06180a4c086828f0bd00a8c118c28a06180a1c3e8028405680a0896a02810100) (_V 12 0x7d002a414980a88492029b06180a4c086828f0bd00a8c118c28a0a4c0a1c3e8028405680a0896a02810100))))))) 32 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h10,h11.1⟩⟩⟩,⟨⟨h11.2,h12.1⟩,⟨h12.2,⟨h15,h16.1⟩⟩⟩⟩,⟨⟨⟨h16.2,h17⟩,⟨h18,⟨h19,h2⟩⟩⟩,⟨⟨h21,h22⟩,⟨h23,⟨h24,h27⟩⟩⟩⟩⟩,⟨⟨⟨⟨h28.1,h28.2⟩,⟨h3,⟨h30,h31⟩⟩⟩,⟨⟨h32,h33⟩,⟨h4,⟨h6,h7⟩⟩⟩⟩,⟨⟨⟨h8,h9⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0:0<= i:=by clear*-ii;omega
  have h1:0<= i-b:=by clear*-bi;omega
  have h4:0<= 1-i-v:=by clear*-iv;omega
  have h6:0<= 1-e:=by clear*-eu;omega
  have h8:0<= k+i:=by clear*-ki;omega
  have h9:0<= 2*k-w-4*v+3*i-b:=by clear*-so;omega
  have h11:0<= r-e-2*((r-e)/2)/\0<= -(r-e-2*((r-e)/2)):=by clear*-er;omega
  have h15:0<= D+1:=by clear*-lo;omega
  have h16:0<= g-8:=by clear*-ge gd0;omega
  have h17:0<= g-8*(g/8)/\0<= -(g-8*(g/8)):=by clear*-gd0;omega
  have h20:0<= r-g:=by clear*-gr;omega
  have h21:0<= w+r-2*g\/0<= r+i-2*g:=by clear*-far;omega
  have h28:0<= y+2:=by clear*-hl;omega
  by_contra! bad64
  have bad:0<= -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear*-bad64;omega
  exact _go 18 (_B 6 (_B 3 (_B 1 (_L D) (_B 2 (_L k) (_L r))) (_B 4 (_L w) (_B 5 (_L i) (_L v)))) (_B 9 (_B 7 (_L b) (_B 8 (_L g) (_L e))) (_B 11 (_B 10 (_L y) (_L ((r-e)/2))) (_B 12 (_L (0:ℤ)) (_L (g/8)))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L zG1) (_L (_p _v4))) (_B 3 (_L (_p (_s _v4 _v6))) (_L zGI))) (_B 6 (_B 5 (_L zHf) (_L (_p (_a _v0 (_n 1))))) (_B 7 (_L (_p (_s _v7 (_n 8)))) (_B 8 (_L (_p (_s _v7 (_m 8 _v12)))) (_L zZt))))) (_B 13 (_B 11 (_B 10 (_L (_p (_s _v2 _v7))) (_L (_al (_p (_s (_a _v3 _v2) (_m 2 _v7))) (_p (_s (_a _v2 _v4) (_m 2 _v7)))))) (_B 12 (_L (_p (_a _v9 (_n 2)))) (_L zHl))) (_B 15 (_B 14 (_L (_p (_s (_n 1) _v8))) (_L (_p (_a _v1 _v4)))) (_B 16 (_L zHc) (_B 17 (_L _0) (_L _0)))))) (_J 10 (_C 10 3 (_V 5 0x210010d010901060104) (_C 12 1 (_V 13 0x6da02910de60a40106428f08ad0a34079028c06180a2dec280db428804340a141bcc283014f0a0834482810100) (_V 12 0x1c300a44106428f0fa00a34079028c06180a2dec281bcc28903860a1c10d0285014f0a0834482810100))) (_V 11 0xe7828ff60e0fa00a340f4028c06180a2c1db828a0a790a1810d028501ca0a081e402810100)) 16 ⟨⟨⟨⟨bad,h0⟩,⟨h1,h11.1⟩⟩,⟨⟨h11.2,h15⟩,⟨h16,⟨h17.1,h17.2⟩⟩⟩⟩,⟨⟨⟨h20,h21⟩,⟨h28,h4⟩⟩,⟨⟨h6,h8⟩,⟨h9,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have near:=hnu un np
  have h0:0<= i:=by clear*-ii;omega
  have h1:0<= i-b:=by clear*-bi;omega
  have h2:0<= b:=by clear*-bn;omega
  have h3:0<= v:=by clear*-vn;omega
  have h4:0<= 1-i-v:=by clear*-iv;omega
  have h6:0<= 1-e:=by clear*-eu;omega
  have h7:0<= r:=by clear*-rn;omega
  have h8:0<= k+i:=by clear*-ki;omega
  have h9:0<= 2*k-w-4*v+3*i-b:=by clear*-so;omega
  have h10:0<= a:=by clear*-an;omega
  have h11:0<= r-e-2*((r-e)/2)/\0<= -(r-e-2*((r-e)/2)):=by clear*-er;omega
  have h16:0<= g-8:=by clear*-ge gd0;omega
  have h17:0<= g-8*(g/8)/\0<= -(g-8*(g/8)):=by clear*-gd0;omega
  have h19:0<= e-v:=by clear*-ve iv ii en;omega
  have h20:0<= k-r+w/\0<= -(k-r+w):=by clear*-kn;omega
  have h23:0<= -v\/0<= r-2:=by clear*-vr iv ii;omega
  have h24:0<= 2*n-a-2*g+w+r\/0<= 4*n-2*g+r+i:=by clear*-nv0;omega
  have h25:0<= r+i-g+2*D:=by clear*-lg;omega
  have h34:0<= y-n+2:=by clear*-near;omega
  have h35:0<= 3-n\/0<= y-3:=by clear*-near;omega
  by_contra! bad64
  have bad:0<= -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear*-bad64;omega
  exact _go 19 (_B 8 (_B 4 (_B 2 (_B 1 (_L D) (_L k)) (_B 3 (_L r) (_L w))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L b) (_L g)))) (_B 12 (_B 10 (_B 9 (_L e) (_L y)) (_B 11 (_L ((r-e)/2)) (_L a))) (_B 14 (_B 13 (_L (g/8)) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_B 16 (_L (0:ℤ)) (_L n)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L zG1) (_L (_p _v4))) (_B 3 (_L (_p (_s _v4 _v6))) (_L (_p _v11)))) (_B 6 (_B 5 (_L zGI) (_L zHf)) (_B 7 (_L (_p (_s _v7 (_n 8)))) (_L (_p (_s _v7 (_m 8 _v12))))))) (_B 12 (_B 10 (_B 9 (_L zZt) (_L (_p (_s _v8 _v5)))) (_B 11 (_L (_p _v6)) (_L (_p (_a (_s _v1 _v2) _v3))))) (_B 14 (_B 13 (_L (_p (_g (_a (_s _v1 _v2) _v3)))) (_L (_al (_p (_g _v5)) (_p (_s _v2 (_n 2)))))) (_B 15 (_L (_al (_p (_a (_a (_s (_s (_m 2 _v16) _v11) (_m 2 _v7)) _v3) _v2)) (_p (_a (_a (_s (_m 4 _v16) (_m 2 _v7)) _v2) _v4)))) (_B 16 (_L (_p (_a (_s (_a _v2 _v4) _v7) (_m 2 _v0)))) (_L (_p _v5))))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L (_p (_a (_s _v9 _v16) (_n 2)))) (_L (_al (_p (_s (_n 3) _v16)) (_p (_s _v9 (_n 3)))))) (_B 20 (_L zHl) (_L (_p (_s (_n 1) _v8))))) (_B 23 (_B 22 (_L (_p _v2)) (_L (_p (_a _v1 _v4)))) (_B 24 (_L zHc) (_L _0)))) (_B 29 (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 14 (_V 13 0x4920a5c049829630150fa00a501860291021a0a3c0c3028e02180a300f3c286030c0a0f58081bf02810100) (_J 18 (_C 1 0 (_V 12 0x4680a6015a02970fa00a52a04c598029206180a441000290021a0a3c1c7828e01ca0a2c2fcc2860100) (_C 4 0 (_C 10 1 (_V 7 0x21a011901140412010e02060105) (_C 0 1 (_V 12 0x8400a6c0fc02970fa00a500a2029306180a4418e828f01860a39482c138c28601780a0819202810100) (_C 7 8 (_C 16 2 (_V 12 0x18e80a7410d029b03f00a5c3e8029402880a4c186029107c00a39482c2c7428601780a0819202810100) (_V 13 0x186029d04630a7010d029b0f800a680fc029707e00a500a2029306180a45482c1f0028401780a0838202810100)) (_V 12 0xb1d0a7010d029b03f00a5c3e8029402880a4c63a029206180a441f0028e520b01780a0819202810100)))) (_V 12 0x21d80a642f402980fa00a504920293c01206180a44086828f01b60a380e7828c01230a1815a02820100))) (_C 10 (-1) (_V 4 0x218011501140105) (_J 13 (_C 2 0 (_C 12 1 (_V 13 0x492029a09fa0a647d0029803f00a5c1860292021a0a3c0a2028d520b02490a203e8028401780a0825982810100) (_V 14 0x186029a0b800a647d0029803f00a5c1860291021a0a3c061828e02880a35482f0c1c3e8028401780a081f802810100)) (_C 7 8 (_C 0 3 (_C 1 (-1) (_V 11 0x209a0a701b6c29a1bd00a645ab82972ee00a50492029223e00a40193828f0bd40a2c19d828a0300) (_C 10 0 (_V 12 0x2f4029c228c0a6c7c8029d1f300a50186029213600a3c492028d039e0a303bf42860f900a1415a02820100) (_V 12 0x2490a682d3029d03f00a5c27e829406180a48086828f02880a35482c169828401780a0825982810100))) (_C 1 0 (_C 4 0 (_V 7 0x31c0119031d01170410010b010a) (_V 11 0x10d029b04630a681f002990b800a740fc02970fa00a50186029202880a35482c05e02820100)) (_V 11 0xbd00a7010d029b04630a680f402990fa00a50186029212480a340e7828c05680a084d802810100))) (_C 12 1 (_V 3 0x81b011a0108) (_C 16 7 (_V 13 0x420029c48180a6c0fc02970fa00a501860291021a0a3c169828e02880a35482c240c28701780a080f002810100) (_C 0 7 (_C 1 (-1) (_V 7 0x119031e011703130710010b010a) (_C 4 0 (_C 10 0 (_V 8 0x81b0220011f021d0114010f01070105) (_C 12 2 (_V 14 0x6180a7049202a10b4c0a800fc029709fa0a501860291021a0a3c0a2028d520b02490a20169828401780a0825982810100) (_V 13 0x9c602a108400a740fc02970fa00a501860291063a0a3c061828e02880a35482c138c28701780a080f002810100))) (_V 12 0x6180a70375c29f0a170a78124829d93170fa00a50186029104630a3c3ff028d030b0a3013542820100))) (_C 1 (-1) (_V 7 0x119031e011703130710010b010a) (_C 4 0 (_C 1 0 (_V 7 0x1190320031f01170410010b010a) (_C 12 2 (_V 13 0x6180a700f4029923180a842f402a004340a743e8029406180a44492028d039e0a30118c28805680a084d802810100) (_V 13 0x301906180a842f402a00fa00a501860291021a0a3c061828e12480a340e7828cc30705680a083f002810100))) (_V 12 0xf31910830a7c2f4029e01860a743e8029406180a44055c28f01860a38492028d039e0a3015a02820100)))))))) (_C 10 0 (_V 4 0x2190114010d0105) (_C 0 2 (_V 11 0x2d3029a03f00a5c3e8029402880a4c186029207c00a3d482c0d7428601780a0819202810100) (_C 12 1 (_V 13 0x8c6029b04340a683e0029903f00a5c1f8029402880a4c1860292520b04630a201f0028401780a0838202810100) (_C 1 2 (_C 5 0 (_C 0 6 (_V 13 0x9c6029b08400a780a2029d03f00a5c3e8029406180a4418e828f01860a39482c138c28701780a080f002810100) (_C 16 7 (_V 13 0x163a029b18e80a7c10d029e02880a740fc02970fa00a50186029107c00a39482c2c7428701780a080f002810100) (_C 12 2 (_V 14 0xf800a648c602a006180a7c10d029e02880a740fc029707e00a501860291520b04630a201f0028401780a082e002810100) (_V 14 0x210029906180a800a2029d03f00a5c2e0029406180a44086828f01860a39482f0c1c108028401780a081f802810100)))) (_V 9 0x31c0219081d01170313010b010a01090104)) (_V 14 0xbd00a70186029b60190f700a50492029306180a44086828f01860a380e7828cc307300405680a0888202810100))))))))) 24 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h10⟩⟩,⟨⟨h11.1,h11.2⟩,⟨h16,h17.1⟩⟩⟩,⟨⟨⟨h17.2,h19⟩,⟨h2,h20.1⟩⟩,⟨⟨h20.2,h23⟩,⟨h24,⟨h25,h3⟩⟩⟩⟩⟩,⟨⟨⟨⟨h34,h35⟩,⟨h4,h6⟩⟩,⟨⟨h7,h8⟩,⟨h9,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have h0:0<= i:=by clear*-ii;omega
  have h1:0<= i-b:=by clear*-bi;omega
  have h2:0<= b:=by clear*-bn;omega
  have h3:0<= v:=by clear*-vn;omega
  have h4:0<= 1-i-v:=by clear*-iv;omega
  have h6:0<= 1-e:=by clear*-eu;omega
  have h9:0<= 2*k-w-4*v+3*i-b:=by clear*-so;omega
  have h10:0<= a:=by clear*-an;omega
  have h11:0<= r-e-2*((r-e)/2)/\0<= -(r-e-2*((r-e)/2)):=by clear*-er;omega
  have h12:0<= 2*u-z-k+r-w/\0<= -(2*u-z-k+r-w):=by clear*-ord zd4;omega
  have h13:0<= D+u-2*(u/2):=by clear*-lo;omega
  have h14:0<= u-2*(u/2)/\0<= 1-u+2*(u/2):=by clear*-ii;omega
  have h15:0<= D+1:=by clear*-lo;omega
  have h16:0<= g-8:=by clear*-ge gd0;omega
  have h17:0<= g-8*(g/8)/\0<= -(g-8*(g/8)):=by clear*-gd0;omega
  have h18:0<= z/\0<= -(z):=by clear*-zz;omega
  have h20:0<= w-2*g-a+r/\0<= -(w-2*g-a+r):=by clear*-wm;omega
  have h21:0<= 2*r+i-4*v-w:=by clear*-wv;omega
  have h22:0<= 4*g+4*r-2*e+5*i+2-5*w:=by clear*-wp;omega
  have h23:0<= -v\/0<= a-1/\0<= 1-a:=by clear*-va iv ii;omega
  have h27:0<= y+2:=by clear*-hl;omega
  have h28:0<= u-4*(u/4)/\0<= 3-u+4*(u/4):=by clear*-ii;omega
  have h29:0<= u-4*(u/4)-1\/0<= y+1:=by clear*-hu1;omega
  have h30:0<= y\/0<= g-9\/0<= -u\/0<= u-4*(u/4)-2\/0<= 4*(u/4)-u:=by clear*-hs ge gd0;omega
  by_contra! bad64
  have bad:0<= -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear*-bad64;omega
  exact _go 23 (_B 10 (_B 5 (_B 2 (_B 1 (_L D) (_L k)) (_B 3 (_L r) (_B 4 (_L w) (_L i)))) (_B 7 (_B 6 (_L v) (_L b)) (_B 8 (_L g) (_B 9 (_L e) (_L y))))) (_B 15 (_B 12 (_B 11 (_L ((r-e)/2)) (_L a)) (_B 13 (_L (g/8)) (_B 14 (_L u) (_L (0:ℤ))))) (_B 17 (_B 16 (_L (0:ℤ)) (_L (0:ℤ))) (_B 18 (_L (u/4)) (_B 19 (_L (u/2)) (_L z)))))) (_B 25 (_B 12 (_B 6 (_B 3 (_B 1 (_L zG1) (_B 2 (_L (_p _v4)) (_L (_p (_s _v4 _v6))))) (_B 4 (_L (_p _v11)) (_B 5 (_L zGI) (_L zHf)))) (_B 9 (_B 7 (_L (_p (_s (_a (_s (_s (_m 2 _v13) _v19) _v1) _v2) _v3))) (_B 8 (_L (_p (_g (_s (_a (_s (_s (_m 2 _v13) _v19) _v1) _v2) _v3)))) (_L (_p (_s (_a _v0 _v13) (_m 2 _v18)))))) (_B 10 (_L (_p (_s _v13 (_m 2 _v18)))) (_B 11 (_L (_p (_a (_s (_n 1) _v13) (_m 2 _v18)))) (_L (_p (_a _v0 (_n 1)))))))) (_B 18 (_B 15 (_B 13 (_L (_p (_s _v7 (_n 8)))) (_B 14 (_L (_p (_s _v7 (_m 8 _v12)))) (_L zZt))) (_B 16 (_L (_p _v19)) (_B 17 (_L (_p (_g _v19))) (_L (_p _v6))))) (_B 21 (_B 19 (_L (_p (_a (_s (_s _v3 (_m 2 _v7)) _v11) _v2))) (_B 20 (_L (_p (_g (_a (_s (_s _v3 (_m 2 _v7)) _v11) _v2)))) (_L (_p (_s (_s (_a (_m 2 _v2) _v4) (_m 4 _v5)) _v3))))) (_B 23 (_B 22 (_L (_p (_s (_a (_a (_s (_a (_m 4 _v7) (_m 4 _v2)) (_m 2 _v8)) (_m 5 _v4)) (_n 2)) (_m 5 _v3)))) (_L (_al (_p (_g _v5)) (_bo (_p (_s _v11 (_n 1))) (_p (_s (_n 1) _v11)))))) (_B 24 (_L (_p (_a _v9 (_n 2)))) (_L (_p (_s _v13 (_m 4 _v17))))))))) (_B 37 (_B 31 (_B 28 (_B 26 (_L (_p (_a (_s (_n 3) _v13) (_m 4 _v17)))) (_B 27 (_L (_al (_p (_s (_s _v13 (_m 4 _v17)) (_n 1))) (_p (_a _v9 (_n 1))))) (_L (_p _v5)))) (_B 29 (_L (_al (_p _v9) (_al (_p (_s _v7 (_n 9))) (_al (_p (_g _v13)) (_al (_p (_s (_s _v13 (_m 4 _v17)) (_n 2))) (_p (_s (_m 4 _v17) _v13))))))) (_B 30 (_L zHl) (_L (_p (_s (_n 1) _v8)))))) (_B 34 (_B 32 (_L zHc) (_B 33 (_L _0) (_L _0))) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0))))) (_B 43 (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0)))) (_B 46 (_B 44 (_L _0) (_B 45 (_L _0) (_L _0))) (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_L _0))))))) (_C 18 0 (_V 15 0xde602a01b700a7d388029e12580a6c79e029717400a49a044379828f18910a30541028b1bcc0a28379828617400a0ca6602810500) (_C 10 2 (_C 17 0 (_V 14 0x10220a21011f051e031d071b041903120111020f060c020605050303) (_C 17 1 (_J 28 (_C 1 4 (_V 12 0x3d082a40fd30a7c7d0029e0c300a708c6029b02170a502ab829205030a44325828c08680a2c2ab82830200) (_V 13 0x8320a9178a02a13eb40a78186029c3b380a6c4d802940fc20a486c8428c04340a2cbc502850fc20a0c15a02820100)) (_J 28 (_V 9 0x621031e011d021c051b0114011203050103) (_J 28 (_V 3 0x422011c0118) (_J 28 (_C 18 2 (_V 4 0x2240422011c010a) (_V 16 0x83202a43d600a84b94029e3b380a6c186029713600a501e4029208320a402af428c0c300a2410d028808320a1c7ac028507900a0c15a02820100)) (_V 14 0x10230a21011f051e031d041c071b03120111020f060c020605050303))))) (_V 16 0x419003a374a40a858d6029e161c0a6d064029818600a5c2af429517cf0a50790029220c80a40434028b20c80a1ce9482851e400a0c56802820400))) (_C 1 4 (_C 4 0 (_V 15 0x14f80a8c61a02a208680a803d0029f0fa00a78aae029b06180a5c262029209d80a4408682900ead0a3010d0288021a0a1c26202830100) (_C 12 1 (_V 16 0x23180a9038202a30f800a8405202a003f00a7c1f8029e02880a741860297521004630a380e4028ba408520707c00a1005e02820100) (_V 13 0x53c80a9037982a20b0c0a7c3e8029e085c0a74891029b06180a5c1db829205a40a4429e428d04340a2c1db82830100))) (_J 22 (_C 7 8 (_C 18 1 (_C 2 7 (_V 9 0x225042401220112010f020c020a01060103) (_V 14 0xf402a50e780a90118c2a30bd00a883e8029e06180a5c4920296039e0a3c10d028b073c0a280e7828605680a084d802810100)) (_C 17 0 (_V 4 0x425022401190109) (_J 26 (_J 28 (_V 15 0x5202a404630a8c3e002a103f00a7c1f8029e06180a700a20296521003900a2e9021481c1f0028401780a082e002810100) (_J 28 (_Z 28 35) (_J 28 (_V 3 0x224011c0109) (_J 28 (_C 18 2 (_V 4 0x2260425011c010a) (_V 15 0xa3e80a9914bc2a33dc00a845e8029e1e780a5d6da02960bd00a54a3e82903cf00a24541028828fa0a1c7b802841b080a0897402810500)) (_Z 26 28))))) (_J 28 (_V 15 0x5202a404630a8c3e002a103f00a7c1f8029e06180a700a20296521003900a2e9021481c1f0028401780a082e002810100) (_J 28 (_Z 28 35) (_J 28 (_V 3 0x224011c0109) (_J 28 (_V 15 0x147d00e9514bc2a33dc00a845e8029e51f40a7079e029a5b680a582f4029528fa0a40541028b28fa0a1c7b802841b080a0897402810500) (_C 17 1 (_V 16 0x39002a608680a90118c2a30f800a840fc029f07e00a780e4029c06180a680a20296521004340a21481c1f0028401780a082e002810100) (_V 15 0x147d00e9914bc2a33dc00a845e8029e1e780a6947d02985b680a582f4029528fa0a40541028b28fa0a1c7b802841b080a0897402810500))))))))) (_C 12 1 (_V 3 0x8240123010e) (_C 2 10 (_V 8 0x3251024011d051b01140112020d0103) (_C 1 9 (_V 13 0x18fa0a9821702a575980a90632029f2ee00a78b12029b12480a5c37b829208900a443acc28d0c9c0a2c37b82830300) (_C 18 4 (_C 10 5 (_V 12 0x126102404280427021e0112010f020d020a010602050103) (_V 16 0xc4882a81b680a9c700c29f452f0a78097029b24900a5c34a429206da0a3c64e028b0db40a281b6828618910a1034a4283046d0a08f0e82810600)) (_C 1 10 (_C 4 0 (_V 10 0x125032903280427011f041b0111011002090107) (_C 12 2 (_V 15 0x25202a525180aa821002a904b80aa021a02a705680a7c3e0029e03580a6c18602971015021a0a40128c28e04340a2008682870100) (_V 13 0x53c80aa837982a80b0c0a7c3e8029e085c0a74891029b06180a5c1db829205a40a4429e428d04340a2c1db82830100))) (_C 8 0 (_V 12 0xe7c2a51f400aa420c829f09ec0a6c30c0297036d0a50118c29208680a2c118c283029e0a084bbc2810200) (_C 3 22 (_C 4 0 (_C 18 5 (_C 13 10 (_V 15 0x1d5a0ab462442a810d00a9c049829f1f400a7830c02971ff80a58118c2920a790a3c21a02880a790a18118c28309aa0a0891d02810200) (_C 7 16 (_C 1 11 (_V 9 0x125052f042e0a2d052b0229011505100507) (_V 14 0xf402a50bd00abc118c2ae0e780ab03e8029e06180a5c4920296039e0a3c10d028b073c0a280e7828605680a084d802810100)) (_V 14 0x6b742ae10640ab46dc02aa0fa00a78186029712480a583e8029208320a4010d028b08320a1c3e8028305680a084d802810100))) (_V 15 0x189600eb15dec2aaaa560a79248029708950a54db602942b7c0a49896029092400a24c9c028862580a1cadf028340e00a0a1afc2810c00)) (_V 12 0x29e42a526c00aac2e7c2aa10640aa07d0029e0c300a5c924029604630a4821a028b04630a0c2b402820200)) (_C 2 11 (_V 12 0x10c1c2ab1b210aa841902a81f400a79d9c029b0c300a5c9b0029404630a4821a028b04630a0c2b402820200) (_C 10 5 (_V 4 0x22c012b011e0105) (_C 12 2 (_V 13 0x8c602ad0edc0ab1eca8106429f08320a78186029701e40a58118c28e04340a2c1db8284014f0a082cb82810100) (_C 0 (-1) (_C 7 26 (_C 12 3 (_C 18 7 (_V 16 0x37980ac712202ad1b700a7d388029e12580a6c79e029717400a49a044379828f18910a34541028b1bcc0a28379828617400a0ca6602810500) (_V 16 0x49c203b102bbd80ec1b6c02ae712c0a78db602970dba0a54a48829403740a492708290577b0a3a4e1028849c20a1c0dd028330a80a0902702810900)) (_V 3 0x830012f010d)) (_V 12 0xe7c2af0c4b0a7cacc029e12480a5c0760295016b0a5030502920c9c0a2c305028303ed0a085b9c2810300)) (_V 13 0xc9c0ab873e02ad0c4b0a7cacc029e12480a5c0760295016b0a503050292039f0a34305028303ed0a085b9c2810300))))))))))))) (_C 18 1 (_C 10 3 (_V 11 0x42504240122021e01160112010f020c020a01060205) (_V 16 0xc4882a51b680a90700c29f452f0a78097029b24900a5c34a42960d290a481b6828f19380a2c36d028a06da0a186244284046d0a08f0e82810600)) (_C 17 0 (_V 4 0x425022401190109) (_J 26 (_C 13 6 (_C 18 2 (_C 12 1 (_J 28 (_V 17 0x3c80a9c12e02a8092c0a84124829f0b0a0a78186029c01e60a580798292f20f970e04340a2c079028af20604960a13580828f02810100) (_J 28 (_V 3 0x828011c010e) (_J 28 (_V 3 0x224011c0109) (_J 28 (_V 4 0x2270425011c010a) (_Z 26 28))))) (_V 16 0x37980a9f12202a81b700a7d388029e12580a6c79e029717400a585d0029268110de60a3c624428d15040a2c6f3028a0de60a18a6602810500)) (_C 12 1 (_V 17 0x20c80a9e5be02a81b740a84079829e06180a5c1cf82a304920a501cf829308320a404b7c28e0c300a2410d028808320a1c36e828405680a083b382810100) (_V 16 0x2a080a9cc3402a6c4880aa06dc029f4e200a78496029b1e780a5c5d0029617400a49a044379828f18910a3454102880de60a18a6602810500))) (_C 12 1 (_V 16 0x25be02a710640a986dd02a101e60a781860297073e0a8c1248294073e0a4c20c829012df0a3810d028b08320a1c36e828405680a083b382810100) (_C 18 4 (_V 16 0xc4880a9cde602a81b700a7d388029e12580a6c79e029717400a585d0029268110de60a3c624428d15040a2c6f3028a0de60a18a6602810500) (_C 2 10 (_V 16 0x4a4a03a73a1c0aa421a02a8030c0a7c672029d13b00a6c186029724640a581f4029524640a48086829025250a3410d0288021a0a1c09702820100) (_C 18 5 (_C 4 0 (_C 10 5 (_V 9 0x3027122c052b071e051601150512060d0905) (_C 12 2 (_V 17 0x4dd80ab461a02ac08680aa00c3029f036c0a78186029d06180a5c0ab02a302ac0a4c086829009bb0a3810d0288021a0a1c30d0284025c0a084d802810100) (_V 16 0xc4880ab4de602aa1b700a7d388029e12580a6c79e029717400a585d0029268110de60a3c624428d15040a2c6f3028a0de60a18a6602810500))) (_V 15 0x3c3a0aac6da02aa18910aa4700c29f5dc00a78097029b24900a5c34a42960d290a481b6828f19380a2c36d028a06da0a1811b42820600)) (_C 12 2 (_V 16 0xaef603ab0127080ea9c4b029e36d80a5c0dd02960dba0a54a48829403740a492708290577b0a39b6c028925d40a21270828730a80a0902702810900) (_V 13 0x1cf80aac312c29f2b300a7849202970c140a580760295016b0a503050292039f0a34327028b03ed0a085b9c2810300))))))) (_C 13 4 (_V 16 0x9bb02a632700a90c4882a11c030a7d14bc29e025c0a6c924029a0d290a5834a429206da0a3c64e028806da0a186244284046d0a08f0e82810600) (_C 7 8 (_J 28 (_V 13 0x9ec2a70b100a84106429f0a180a78186029cf4167914f41204340a2c1620284014f0a082ad42810100) (_J 28 (_Z 28 39) (_J 28 (_Z 28 38) (_J 28 (_V 16 0x4b7c2a741900a946dd02a101e60a78419029c06180a681cf82a304920a501cf829308320a4010d028b08320a1c36e828405680a083b382810100) (_C 17 1 (_V 3 0x1260428011c) (_V 16 0x4b7c2a741900aa06dd02a101e60a78186029a10640a601cf82a304920a501cf829308320a4010d028b08320a1c36e828405680a083b382810100)))))) (_C 12 1 (_V 3 0x1270828010e) (_C 10 5 (_V 14 0x225a82a9019eb80ea051f429f7d6b0a7879e029a3a4d0a582ad4295025d0a50e93429233d70a34541028b44b50a141a2c2820500) (_V 13 0x15ba0aa4625829f4ded0a78924029a121f0a5809ec29502d60a50487c29219380a2c2b7428407da0a08cf5c2810600)))))))))))) 32 ⟨⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨h10,⟨h11.1,h11.2⟩⟩⟩,⟨⟨h12.1,⟨h12.2,h13⟩⟩,⟨h14.1,⟨h14.2,h15⟩⟩⟩⟩,⟨⟨⟨h16,⟨h17.1,h17.2⟩⟩,⟨h18.1,⟨h18.2,h2⟩⟩⟩,⟨⟨h20.1,⟨h20.2,h21⟩⟩,⟨⟨h22,h23⟩,⟨h27,h28.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨h28.2,⟨h29,h3⟩⟩,⟨h30,⟨h4,h6⟩⟩⟩,⟨⟨h9,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end
section
private theorem weD (x:ℤ):0 <= (-1)+(-x)\/0 <= x:=by omega
private theorem wdz (x:ℤ):0 <= (-x)\/0 <= (-1)+x:=by omega
private theorem wc0 (a b x:ℤ) (h:a + b = -1):0 <= a+(-x)\/0 <= b+x:=by omega
private theorem wfD (x:ℤ):0 <= 1+(2)*(x/2)+(-x):=by omega
private theorem zAL (x:ℤ):0 <= (-2)*(x/2)+x:=by omega
private theorem wwP (x:ℤ):0 <= 3+(4)*(x/4)+(-x):=by omega
private theorem zaV (x:ℤ):0 <= (-4)*(x/4)+x:=by omega
private theorem zCc (x:ℤ):0 <= 7+(8)*(x/8)+(-x):=by omega
private theorem wwp (a b:ℤ):0 <= 3+(4)*((a-b)/4)+(-a)+b:=by omega
private theorem zbG (a b:ℤ):0 <= (-4)*((a-b)/4)+a+(-b):=by omega
namespace ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x0
open Lean (RArray)
open Int.Internal.Linear
private noncomputable abbrev pZB {α:Type}:= @RArray.branch α
private noncomputable abbrev pZL {α:Type}:= @RArray.leaf α
private noncomputable abbrev pZV:=Expr.var
private noncomputable abbrev pZK:=Expr.num
private abbrev pZM:=Expr.mulL
private noncomputable abbrev pZA:=Expr.add
private abbrev pZS:=Expr.sub
private noncomputable abbrev pZN:=Expr.neg
private abbrev pZF:=Formula.le
private abbrev pZT:=Formula.lt
private abbrev pZO:=Formula.alt
private abbrev pZP:=Formula.both
private noncomputable abbrev pZQ:=Formula.le (.num 0)
private abbrev pZH (e:Expr):RArray Formula:=.leaf (.le (.num 0) e)
private noncomputable abbrev pZC (t:ℤ) (i:ℕ):=Expr.mulL t (.var i)
private noncomputable abbrev pZD (i:ℕ):=Expr.neg (.var i)
private abbrev nPT:=(pZV 10)
private abbrev nP6:=(pZL (pZQ nPT))
private abbrev nPV:=(pZD 7)
private abbrev zT2:=(pZL (pZQ (pZA nPV nPT)))
private abbrev nPF:=(pZK 1)
private abbrev nPH:=(pZD 8)
private abbrev zq9:=(pZL (pZQ (pZA nPF nPH)))
private abbrev nP7:=(pZC (-2) 3)
private abbrev nPB:=(pZV 12)
private abbrev xsU:=(pZL (pZQ (pZA (pZA nP7 nPH) nPB)))
private abbrev nPx:=(pZC (2) 3)
private abbrev nPI:=(pZV 8)
private abbrev nPG:=(pZD 12)
private abbrev xqh:=(pZL (pZQ (pZA (pZA nPx nPI) nPG)))
private abbrev zNg:=(pZL (pZQ nPB))
private abbrev nPD:=(pZV 11)
private abbrev xs7:=(pZL (pZQ (pZA nPT nPD)))
private abbrev nPu:=(pZC (2) 11)
private abbrev xf7:=(pZA (pZA nPV (pZC (3) 10)) nPu)
private abbrev zX7:=(pZC (-4) 14)
private abbrev nPN:=(pZD 15)
private abbrev qp8:=(pZL (pZQ (pZA (pZA xf7 zX7) nPN)))
private abbrev nPe:=(pZV 6)
private abbrev nP1:=(pZL (pZQ nPe))
private abbrev zFH:=(pZC (-4) 5)
private abbrev nPR:=(pZV 16)
private abbrev nPJ:=(pZD 16)
private abbrev nPK:=(pZD 11)
private abbrev nPC:=(pZV 13)
private abbrev qpQ:=(pZL (pZQ (pZA (pZA (pZA (pZA nPK nPB) nPC) nPN) nPJ)))
private abbrev nPO:=(pZD 13)
private abbrev nPP:=(pZV 15)
private abbrev qp2:=(pZL (pZQ (pZA (pZA (pZA (pZA nPD nPG) nPO) nPP) nPR)))
private abbrev nPZ:=(pZV 1)
private abbrev zEc:=(pZC (-2) 4)
private abbrev zxA:=(pZC (2) 4)
private abbrev zQ6:=(pZA nPF (pZC (2) 0))
private abbrev nPi:=(pZD 6)
private abbrev nP8:=(pZL (pZQ (pZA zQ6 nPi)))
private abbrev nPQ:=(pZD 9)
private abbrev nPE:=(pZV 9)
private abbrev nP9:=(pZL (pZQ nPE))
private abbrev zz3:=(pZQ nPQ)
private abbrev xue:=(pZA nPT nPB)
private abbrev nPA:=(pZN nPF)
private abbrev zo4:=(pZA nPA (pZC (-2) 0))
private abbrev qpO:=(pZC (-16) 2)
private abbrev zFl:=(pZC (3) 9)
private abbrev zVJ:=(pZA nPA (pZD 0))
private abbrev nPk:=(pZV 0)
private abbrev nPf:=(pZL (pZO (pZQ zVJ) (pZQ nPk)))
private abbrev qpp:=(pZO (pZQ (pZA nPA (pZD 2))) (pZQ (pZV 2)))
private abbrev nPo:=(pZD 3)
private abbrev qQe:=(pZA nPA nPo)
private abbrev nPg:=(pZV 3)
private abbrev zPO:=(pZL (pZO (pZQ qQe) (pZQ nPg)))
private abbrev nPp:=(pZD 1)
private abbrev qRF:=(pZA nPA nPp)
private abbrev zWq:=(pZL (pZO (pZQ qRF) (pZQ nPZ)))
private abbrev qpY:=(pZQ (pZA nPA nPD))
private abbrev zzk:=(pZL (pZO (pZQ nPK) qpY))
private abbrev nPa:=(pZV 4)
private abbrev zwH:=(pZC (-2) 5)
private abbrev nPW:=(pZD 4)
private abbrev zJd:=(pZA nPA nPW)
private abbrev zux:=(pZC (2) 5)
private abbrev nPb:=(pZV 7)
private abbrev nPv:=(pZL (pZQ nPb))
private abbrev qfw:=(pZB 1 nP6 nPv)
private abbrev nPL:=(pZV 14)
private abbrev zzz:=(pZL (pZQ nPL))
private abbrev qos:=(pZL (pZQ (pZA (pZA zEc nPH) nPB)))
private abbrev qz4:=(pZL (pZQ (pZA (pZA zxA nPI) nPG)))
private abbrev zzf:=(pZL (pZQ nPR))
private abbrev zYI:=(pZC (4) 2)
private abbrev xqm:=(pZL (pZQ (pZA zYI nPQ)))
private abbrev xrI:=(pZA (pZA nPZ zwH) nPC)
private abbrev qS0:=(pZL (pZQ (pZA (pZA nPF zux) nPO)))
private abbrev qx7:=(pZA nPF (pZD 2))
private abbrev zMP:=(pZL (pZQ (pZA qx7 nPx)))
private abbrev nPq:=(pZK 4)
private abbrev nPm:=(pZN nPq)
private abbrev zB9:=(pZL (pZQ (pZA nPm nPE)))
private abbrev xGm:=(pZA nPA (pZV 2))
private abbrev zQe:=(pZL (pZQ xGm))
private abbrev qfe:=(pZL (pZQ nPJ))
private abbrev xte:=(pZL (pZQ (pZA nPQ nPB)))
private abbrev zuU:=(pZC (-2) 9)
private abbrev zpb:=(pZC (2) 9)
private abbrev qtw:=(pZA (pZA nPe zpb) nPG)
private abbrev xq1:=(pZA (pZA zo4 (pZC (-2) 1)) (pZC (-16) 3))
private abbrev xqs:=(pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA xq1 (pZC (7) 7)) nPI) zFl) (pZC (-25) 10)) (pZC (-12) 11)) (pZC (-3) 12)) (pZC (18) 14)) (pZC (6) 15))
private abbrev nPU:=(pZK 2)
private abbrev nPS:=(pZN nPU)
private abbrev zGX:=(pZL (pZO (pZQ (pZA nPF nPW)) (pZQ (pZA nPS nPa))))
private abbrev nPX:=(pZK 3)
private abbrev xfA:=(pZO (pZQ (pZA nPX nPN)) (pZQ (pZA nPm nPP)))
private abbrev quZ:=(pZA nPS nPC)
private abbrev nPc:=(pZD 5)
private abbrev nPh:=(pZV 5)
private abbrev zxr:=(pZL (pZO (pZQ nPc) (pZQ (pZA nPA nPh))))
private abbrev nPd:=(pZN nPX)
private abbrev qt5:=(pZO (pZQ (pZA nPU nPK)) (pZQ (pZA nPd nPD)))
private abbrev qyt:=(pZQ (pZA nPS (pZV 2)))
private abbrev zAD:=(pZL (pZO (pZQ qx7) qyt))
private abbrev qOL:=(pZO (pZQ (pZD 0)) (pZQ (pZA nPA nPk)))
private abbrev qUy:=(pZB 1 nP9 nP1)
private abbrev qNh:=(pZL (pZQ (pZA nPi nPE)))
private abbrev xpQ:=(pZB 2 qUy (pZB 3 qNh zzz))
private abbrev qIf:=(pZA nPF nPV)
private abbrev xAt:=(pZA (pZA zEc nPV) nPB)
private abbrev xCr:=(pZB 7 (pZL (pZQ (pZA (pZA zxA nPb) nPG))) zNg)
private abbrev nP2:=(pZC (2) 10)
private abbrev xT3:=(pZA (pZA nPi zFl) nP2)
private abbrev xNk:=(pZA (pZA xT3 zX7) nPN)
private abbrev qfa:=(pZL (pZQ nPh))
private abbrev qUE:=(pZL (pZQ (pZA zYI nPH)))
private abbrev nPY:=(pZD 10)
private abbrev qVv:=(pZL (pZQ (pZA (pZA (pZA (pZA nPY nPB) nPC) nPN) nPJ)))
private abbrev qTw:=(pZL (pZQ (pZA (pZA (pZA (pZA nPT nPG) nPO) nPP) nPR)))
private abbrev qUX:=(pZL (pZQ (pZA zQ6 nPc)))
private abbrev qVr:=(pZL (pZQ (pZA nPm nPI)))
private abbrev nPy:=(pZL (pZQ nPC))
private abbrev zSi:=(pZQ nPO)
private abbrev nP3:=(pZC (-2) 8)
private abbrev xHp:=(pZA (pZA nPc nP3) nPD)
private abbrev xsp:=(pZO (pZQ (pZA (pZA xHp nPB) nPP)) (pZQ (pZA (pZA (pZA nP3 nPE) nPu) nPB)))
private abbrev xDz:=(pZL (pZQ (pZA (pZA (pZA nPZ nPH) nPE) nPB)))
private abbrev nPs:=(pZN (pZK 5))
private abbrev qUG:=(pZQ (pZA nPs nPI))
private abbrev qzv:=(pZQ (pZA nPA nPR))
private abbrev xrE:=(pZQ (pZA nPA nPJ))
private abbrev qUU:=(pZQ (pZA nPX nPK))
private abbrev zBp:=(pZN (pZK 6))
private abbrev xut:=(pZL (pZO (pZQ (pZA nPX nPH)) (pZO qUG (pZO qzv (pZO xrE (pZO qUU (pZQ (pZA zBp nPZ))))))))
private abbrev qy3:=(pZA nPS nPZ)
private abbrev jTd:=(pZO (pZQ (pZA nPX nPH)) (pZO qUG (pZO qzv (pZO xrE (pZQ qy3)))))
private abbrev zCY:=(pZC (3) 8)
private abbrev zHV:=(pZL (pZO zz3 (pZQ (pZA nPA nPE))))
private abbrev zKI:=(pZQ nPa)
private abbrev qzn:=(pZO (pZQ zJd) zKI)
private abbrev qdV:=(pZQ (pZA nPA nPT))
private abbrev qAH:=(pZO (pZQ nPY) qdV)
private abbrev jqy:=(pZO (pZQ (pZA nPF nPN)) (pZQ (pZA nPS nPP)))
private abbrev nPM:=(pZD 14)
private abbrev qUf:=(pZQ (pZA nPA nPL))
private abbrev qdP:=(pZL (pZO (pZQ nPM) qUf))
private abbrev qAT:=(pZA nPF nPY)
private abbrev jk0:=(pZL (pZQ (pZA qAT nPM)))
private abbrev zEy:=(pZL (pZQ nPI))
private abbrev qSS:=(pZB 6 zEy zq9)
private abbrev xgh:=(pZA nPi zuU)
private abbrev qyD:=(pZA xgh nPB)
private abbrev nP4:=(pZC (2) 12)
private abbrev zIb:=(pZC (4) 9)
private abbrev jIs:=(pZA (pZA nPU nP3) zIb)
private abbrev jpN:=(pZA (pZA jIs (pZC (5) 10)) (pZC (4) 12))
private abbrev jHo:=(pZO (pZQ (pZA nPq nPG)) (pZQ (pZA nPs nPB)))
private abbrev qUv:=(pZQ (pZA nPU nPG))
private abbrev zKQ:=(pZL (pZO qUv (pZQ (pZA nPd nPB))))
private abbrev xYR:=(pZO (pZQ (pZA nPq nPQ)) (pZQ (pZA nPs nPE)))
private abbrev zER:=(pZC (-2) 10)
private abbrev zE5:=(pZL (pZO (pZQ nPo) (pZQ (pZA nPA nPg))))
private abbrev zBs:=(pZL (pZQ nPD))
private abbrev xnn:=(pZL (pZQ (pZA nPV nPD)))
private abbrev nPz:=(pZL (pZQ nPP))
private abbrev zZJ:=(pZA nPF nPK)
private abbrev qy5:=(pZL (pZQ (pZA zZJ nPN)))
private abbrev zFo:=(pZC (-2) 2)
private abbrev zGf:=(pZC (2) 2)
private abbrev jjw:=(pZL (pZQ (pZA nPD nPB)))
private abbrev zrZ:=(pZC (-4) 15)
private abbrev qUu:=(pZL (pZQ (pZA (pZA (pZA (pZA nPV (pZC (3) 11)) nP4) zrZ) nPJ)))
private abbrev nPj:=(pZV 17)
private abbrev nPl:=(pZD 17)
private abbrev qGT:=(pZL (pZQ (pZA (pZA (pZA (pZA nPG nPC) nPL) nPJ) nPl)))
private abbrev qPQ:=(pZL (pZQ (pZA (pZA (pZA (pZA nPB nPO) nPM) nPR) nPj)))
private abbrev qe6:=(pZC (-2) 16)
private abbrev zvy:=(pZQ nPN)
private abbrev qAd:=(pZC (-4) 3)
private abbrev qgV:=(pZC (4) 3)
private abbrev qU6:=(pZL (pZQ (pZA nPU nPT)))
private abbrev qSx:=(pZC (-5) 13)
private abbrev zM2:=(pZC (4) 16)
private abbrev jBw:=(pZO (pZQ (pZA nPU nPO)) (pZQ (pZA nPd nPC)))
private abbrev qze:=(pZA nPA nPZ)
private abbrev zSr:=(pZC (-2) 11)
private abbrev qEG:=(pZC (-2) 12)
private abbrev zyt:=(pZC (2) 15)
private abbrev zUW:=(pZC (-2) 15)
private abbrev qfC:=(pZA nPS nPg)
private abbrev qUY:=(pZA nPF nPo)
private abbrev qYU:=(pZA nPF nPG)
private abbrev qUT:=(pZO (pZQ qYU) (pZQ (pZA nPS nPB)))
private abbrev ztM:=(pZL (pZO (pZQ nPH) (pZQ (pZA nPA nPI))))
private abbrev qeV:=(pZL (pZO zvy (pZQ (pZA nPA nPP))))
private abbrev zPk:=(pZA nPF nPp)
private abbrev jh9:=(pZL (pZQ (pZA (pZA nP7 nPH) nPC)))
private abbrev jg9:=(pZL (pZQ (pZA (pZA nPx nPI) nPO)))
private abbrev qjB:=(pZL (pZQ nPj))
private abbrev xt3:=(pZL (pZQ (pZA (pZC (-4) 1) nPE)))
private abbrev qe5:=(pZC (4) 1)
private abbrev qeI:=(pZL (pZQ (pZA qe5 nPQ)))
private abbrev jzC:=(pZB 12 (pZB 11 nP1 qjB) (pZB 13 xt3 qeI))
private abbrev xcV:=(pZL (pZQ (pZA zFH nPL)))
private abbrev qZp:=(pZA nPX (pZC (4) 5))
private abbrev qVT:=(pZL (pZQ (pZA qZp nPM)))
private abbrev zJR:=(pZL (pZQ (pZA zPk zGf)))
private abbrev jf4:=(pZA (pZA nPq (pZC (-4) 8)) (pZC (8) 9))
private abbrev zLk:=(pZL (pZQ qze))
private abbrev zMs:=(pZL (pZQ nPl))
private abbrev qz7:=(pZL (pZQ (pZA nPI nPN)))
private abbrev jkx:=(pZL (pZQ (pZA (pZA (pZC (-4) 4) nPI) nPM)))
private abbrev jom:=(pZA (pZA nPF (pZC (4) 4)) nPH)
private abbrev FeZ:=(pZL (pZQ (pZA jom nPL)))
private abbrev Fcw:=(pZO (pZQ (pZA (pZA nPA zFH) nPL)) (pZQ (pZA nPF nPT)))
private abbrev jZY:=(pZO (pZQ (pZA nPX nPQ)) (pZO (pZQ (pZA nPs nPE)) (pZO (pZQ nPM) (pZO (pZQ (pZA (pZC (4) 5) nPM)) (pZO (pZQ (pZA (pZA nPS zFH) nPL)) (pZQ nPT))))))
private abbrev jXV:=(pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA zo4 qpO) (pZC (7) 7)) zCY) zIb) (pZC (-6) 10)) (pZC (-24) 11)) (pZC (-8) 12)) qSx) (pZC (16) 15)) zM2)))
private abbrev qoP:=(pZL (pZO (pZQ zPk) (pZQ qy3)))
private abbrev Xc6:=(pZO (pZQ (pZA nPU nPo)) (pZQ (pZA nPd nPg)))
private abbrev qTp:=(pZA nPA nPa)
private abbrev zFM:=(pZL (pZO (pZQ nPW) (pZQ qTp)))
private abbrev jRh:=(pZO (pZQ (pZA nPX nPJ)) (pZQ (pZA nPm nPR)))
private abbrev qef:=(pZL (pZO (pZQ (pZA nPA nPc)) (pZQ nPh)))
private abbrev jUJ:=(pZO (pZQ (pZA (pZA nPa nPh) nPH)) (pZQ (pZA (pZA zJd nPc) nPI)))
private abbrev zv8:=(pZN (pZK 7))
private abbrev zQc:=(pZL (pZO (pZQ qUY) (pZQ qfC)))
private abbrev jLi:=(pZO (pZQ (pZA (pZK 6) nPM)) (pZQ (pZA zv8 nPL)))
private abbrev qDZ:=(pZO (pZQ (pZA nPF nPc)) (pZQ (pZA nPS nPh)))
private abbrev zNl:=(pZQ (pZA nPF nPi))
private abbrev VCt:=(pZL (pZQ (pZA zQ6 nPW)))
private abbrev zVl:=(pZC (-2) 7)
private abbrev qz3:=(pZC (4) 7)
private abbrev zPw:=(pZC (4) 15)
private abbrev qTy:=(pZA nPm nPB)
private abbrev jRc:=(pZO (pZQ (pZA nPX nPG)) (pZQ qTy))
private abbrev Fdt:=(pZO (pZQ qAT) (pZQ (pZA nPS nPT)))
private abbrev qUW:=(pZQ (pZA nPA nPe))
private abbrev zEz:=(pZL (pZO (pZQ nPi) qUW))
private abbrev zGv:=(pZC (2) 13)
private abbrev FnL:=(pZL (pZQ (pZA (pZA (pZA nPD zGv) zrZ) nPJ)))
private abbrev jYt:=(pZL (pZO (pZQ (pZD 2)) (pZQ xGm)))
private abbrev qSI:=(pZO (pZQ (pZA nPX nPc)) (pZQ (pZA nPm nPh)))
private abbrev zPr:=(pZC (-2) 13)
private abbrev qzu:=(pZN (pZK 13))
private abbrev FMA:=(pZL (pZO zNl (pZQ (pZA nPS nPe))))
private abbrev qT0:=(pZL (pZQ (pZA nPH nPD)))
private abbrev xh2:=(pZA nPF nPQ)
private abbrev qp7:=(pZQ xh2)
private abbrev FfZ:=(pZA (pZA zEc nPQ) nPC)
private abbrev FdW:=(pZA (pZA zxA nPE) nPO)
private abbrev Ffd:=(pZA (pZA nPH (pZC (3) 11)) nP4)
private abbrev qz5:=(pZC (-4) 16)
private abbrev nPn:=(pZV 18)
private abbrev nPr:=(pZD 18)
private abbrev xp9:=(pZL (pZQ (pZA zQ6 nPV)))
private abbrev xxg:=(pZL (pZQ (pZA zPk nPx)))
private abbrev jRD:=(pZL (pZQ (pZA nPU nPL)))
private abbrev qFc:=(pZQ (pZA nPA nPY))
private abbrev Fd0:=(pZA (pZA zo4 (pZD 2)) (pZC (-16) 3))
private abbrev xbp:=(pZA nPA nPM)
private abbrev jXd:=(pZO (pZQ nPG) (pZQ (pZA nPA nPB)))
private abbrev zRw:=(pZC (-4) 11)
private abbrev qwA:=(pZC (4) 11)
private abbrev zHo:=(pZC (2) 8)
private abbrev qZ4:=(pZO (pZQ nPJ) qzv)
private abbrev xvt:=(pZA nPS nPj)
private abbrev Fd1:=(pZO (pZQ (pZA nPF nPl)) (pZQ xvt))
private abbrev jUh:=(pZL (pZQ (pZA qAT nPN)))
private abbrev jXL:=(pZA (pZA xf7 zrZ) nPJ)
private abbrev jRX:=(pZL (pZQ (pZA (pZA (pZA (pZA nPK nPB) nPL) nPJ) nPl)))
private abbrev Fc3:=(pZL (pZQ (pZA (pZA (pZA (pZA nPD nPG) nPM) nPR) nPj)))
private abbrev xpp:=(pZA xue nPJ)
private abbrev FaA:=(pZA (pZA qZp nPH) nPL)
private abbrev qKK:=(pZL (pZQ (pZA nPU nPC)))
private abbrev jLe:=(pZL (pZQ (pZA (pZA (pZA zFH nPI) nPC) nPM)))
private abbrev xi7:=(pZL (pZQ (pZA (pZV 2) nPT)))
private abbrev jR5:=(pZO qUv (pZO (pZQ nPH) (pZO (pZQ (pZA nPS nPI)) (pZO (pZQ (pZA nPS nPe)) (pZO (pZO qdV qFc) qyt)))))
private abbrev FdG:=(pZO (pZQ (pZA nPA nPH)) (pZO (pZQ (pZA nPA nPI)) (pZO qFc (pZO qdV (pZO zNl (pZO (pZQ (pZA nPd nPe)) qyt))))))
private abbrev FdJ:=(pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA Fd0 (pZC (6) 7)) zCY) zpb) (pZC (-21) 10)) (pZC (-6) 11)) (pZC (-5) 12)) zPr) (pZC (16) 15)) (pZC (5) 16)))
private abbrev Fes:=(pZO qUU (pZQ (pZA nPm nPD)))
private abbrev jOs:=(pZO (pZQ (pZA nPS nPc)) (pZQ (pZA nPF nPh)))
private abbrev xni:=(pZA nPF nPk)
private abbrev FdK:=(pZO (pZQ zZJ) (pZQ (pZA nPS nPD)))
private abbrev zF6:=(pZL (pZO (pZQ nPV) (pZQ (pZA nPA nPb))))
private abbrev qRs:=(pZA nPA nPi)
private abbrev Feu:=(pZO (pZQ (pZA nPU nPp)) (pZQ (pZA nPd nPZ)))
private abbrev xqS:=(pZL (pZQ (pZA nPF nPZ)))
private abbrev xs4:=(pZA (pZA nPA (pZC (-4) 0)) (pZC (-4) 1))
private abbrev jOI:=(pZL (pZQ (pZA xh2 nPO)))
private abbrev jZM:=(pZA (pZA xT3 (pZC (-4) 13)) nPM)
private abbrev jMm:=(pZA (pZA (pZA (pZA nPY nPD) nPB) nPM) nPN)
private abbrev jTK:=(pZA (pZA (pZA (pZA nPT nPK) nPG) nPL) nPP)
private abbrev jZZ:=(pZL (pZQ (pZA (pZA nPF zxA) nPG)))
private abbrev jPb:=(pZL (pZQ (pZA nPb nPO)))
private abbrev FdF:=(pZA (pZA (pZA (pZA (pZA xs4 (pZC (-24) 3)) (pZC (6) 6)) (pZC (-6) 7)) (pZC (6) 8)) (pZC (-19) 9))
private abbrev Fe5:=(pZL (pZQ (pZA zYI nPY)))
private abbrev qha:=(pZC (-2) 6)
private abbrev xco:=(pZA nPm nPT)
private abbrev Fby:=(pZA (pZA (pZA nPA qgV) nPE) nPY)
private abbrev VLC:=(pZA (pZA qAd nPQ) nPT)
private abbrev xmU:=(pZL (pZQ xni))
private abbrev VZU:=(pZA (pZA nPH nPE) nPT)
private abbrev xoB:=(pZA (pZA nPA (pZC (-41) 0)) qpO)
private abbrev XfT:=(pZL (pZQ (pZA qIf nPK)))
private abbrev VGS:=(pZA (pZA (pZA (pZA nPW (pZC (3) 7)) zHo) zRw) nPG)
private abbrev FtY:=(pZL (pZQ (pZA qe5 nPi)))
private abbrev XnZ:=(pZA (pZA VZU nPG) nPO)
private abbrev VT8:=(pZA (pZA (pZA (pZA nPI nPQ) nPY) nPB) nPC)
private abbrev xqO:=(pZA nPm nPe)
private abbrev FF2:=(pZL (pZQ (pZA nPh nPK)))
private abbrev FDz:=(pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA xoB (pZC (-3) 4)) (pZC (-15) 5)) (pZC (41) 6)) (pZC (-100) 7)) (pZC (-41) 8)) (pZC (-41) 9)) (pZC (100) 11)) (pZC (11) 12)) (pZC (-85) 13)))
private abbrev Fw3:=(pZL (pZO zSi (pZQ (pZA nPA nPC))))
private abbrev FZA:=(pZO (pZQ (pZA nPF (pZD 0))) (pZQ (pZA nPS nPk)))
private abbrev xpl:=(pZO (pZQ (pZA nPU nPH)) (pZQ (pZA nPd nPI)))
private abbrev nPEP:=(pZO (pZQ (pZA nPU (pZD 2))) (pZQ (pZA nPd (pZV 2))))
private abbrev zoJ:=(pZV 20)
private abbrev nPt:=(pZD 20)
private abbrev nPw:=(pZD 21)
private abbrev zou:=(pZV 19)
private abbrev nP0:=(pZD 19)
private abbrev nP5:=(pZV 21)
private abbrev qpS:=(pZC (-4) 7)
private abbrev xcD:=(pZL (pZQ (pZA qx7 zxA)))
private abbrev xud:=(pZA (pZA (pZA nPA (pZC (-8) 0)) nPp) nPo)
private abbrev VrD:=(pZL (pZQ (pZA nPY nPL)))
private abbrev Vus:=(pZL (pZQ (pZA (pZA nPF nPM) nP0)))
private abbrev Fk4:=(pZA (pZA zwH nPK) nPR)
private abbrev Fts:=(pZA (pZA zux nPD) nPJ)
private abbrev FNd:=(pZA (pZA (pZA (pZA nPY (pZC (3) 14)) zyt) (pZC (-4) 19)) nPt)
private abbrev jMX:=(pZQ (pZA (pZC (-4) 2) nPB))
private abbrev Flq:=(pZL (pZQ (pZA zYI nPG)))
private abbrev FeR:=(pZA (pZA (pZA (pZA nPN nPR) nPn) nPt) nPw)
private abbrev Ftj:=(pZA (pZA (pZA (pZA nPP nPJ) nPr) zoJ) nP5)
private abbrev jXY:=(pZL (pZQ (pZA (pZA nPZ nP3) nPn)))
private abbrev Fak:=(pZL (pZQ (pZA (pZA nPF zHo) nPr)))
private abbrev jZ6:=(pZL (pZQ (pZA zQ6 nPQ)))
private abbrev jUz:=(pZL (pZQ (pZA qpS nPn)))
private abbrev jY4:=(pZL (pZQ (pZA (pZA nPX qz3) nPr)))
private abbrev xjf:=(pZA (pZA nPL nPR) nPt)
private abbrev Fcy:=(pZL (pZQ (pZA nPD nP0)))
private abbrev jUS:=(pZA (pZA nPQ qEG) nPR)
private abbrev Fbs:=(pZA (pZA nPE nP4) nPJ)
private abbrev jL8:=(pZA (pZA (pZA nPX (pZC (4) 6)) nPK) nPn)
private abbrev jXP:=(pZL (pZQ (pZA nPU nPj)))
private abbrev jMW:=(pZL (pZQ (pZA (pZA (pZA (pZC (-4) 6) nPD) nPj) nPr)))
private abbrev jOb:=(pZL (pZO (pZQ (pZA nPX nPG)) (pZO (pZQ (pZA nPs nPB)) (pZO (pZQ nPr) (pZO (pZQ (pZA qz3 nPr)) (pZO (pZQ (pZA (pZA nPS qpS) nPn)) (pZQ nPC)))))))
private abbrev jXN:=(pZL (pZO (pZQ nP0) qp7))
private abbrev jTc:=(pZL (pZQ (pZA nPg nPL)))
private abbrev Fad:=(pZO (pZQ (pZA nPA nPK)) (pZO qpY (pZO (pZQ xbp) (pZO qUf (pZO qp7 (pZO (pZQ (pZA nPd nPE)) (pZQ qfC)))))))
private abbrev Fbr:=(pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA xud (pZC (-64) 4)) (pZC (14) 10)) nPD) (pZC (9) 12)) (pZC (-3) 13)) (pZC (-66) 14)) (pZC (-19) 15)) (pZC (-21) 16)) (pZC (-6) 17)) (pZC (52) 19)) (pZC (17) 20))
private abbrev jRG:=(pZO (pZQ (pZA nPS nPi)) (pZQ (pZA nPF nPe)))
end ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x0
open ProximityPrize.SubmissionBinaryLower.ugQ.ZPP8Pay74x0
private abbrev WD:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.step
private noncomputable abbrev WS:=ProximityPrize.SubmissionBinaryLower.ugQ.Proof.sum
set_option maxHeartbeats 28000000
set_option maxRecDepth 18000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugQ
variable {i b v k r e w g a z u n D c h y ht tw M cr height mark pure out ch fer sy:ℤ}
private def qBZ:=(pZB 13 (pZB 6 (pZB 3 (pZB 1 nP6 (pZB 2 zT2 zq9)) (pZB 4 xsU (pZB 5 xqh zNg))) (pZB 9 (pZB 7 xs7 (pZB 8 qp8 nP1)) (pZB 11 (pZB 10 (pZL (pZQ (pZA zFH nPR))) (pZL (pZQ (pZA (pZC (4) 5) nPJ)))) (pZB 12 qpQ qp2)))) (pZB 20 (pZB 16 (pZB 14 (pZL (pZQ (pZA (pZA nPZ zEc) nPC))) (pZB 15 (pZL (pZQ (pZA (pZA nPF zxA) nPO))) nP8)) (pZB 18 (pZB 17 (pZL (pZQ (pZA (pZA (pZK 7) (pZC (8) 2)) nPQ))) nP9) (pZB 19 (pZL zz3) (pZL (pZQ (pZA xue nPN)))))) (pZB 23 (pZB 21 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA zo4 (pZC (-2) 1)) qpO) (pZC (7) 7)) nPI) zFl) (pZC (-25) 10)) (pZC (-12) 11)) (pZC (-3) 12)) (pZC (18) 14)) (pZC (6) 15)))) (pZB 22 nPf (pZL qpp))) (pZB 25 (pZB 24 zPO zWq) (pZB 26 zzk (pZL (pZO (pZQ (pZA nPa zwH)) (pZQ (pZA zJd zux)))))))))
private theorem xhV (c:Int.Internal.Linear.Context) (h:present c qBZ):False:=
 sumFalse c qBZ
  (WD 21 (jI 132227 0x54c8) (WD 22 (jI 398723 0x790010) (WD 23 (jI 131716 0x408e0a) (WD 24 (WD 25 (WD 26 (jI 656016 0x7440a067c1812214026e1cba4204291) (jI 664208 0x1763f3092c01e6998c51110292444)) (jI 664462 0xb387e304202de1aa2414490e8)) (jI 664205 0x318fcc220580ad10b0292444)))))
  h (by decide +kernel)
private def qDA:=(pZB 16 (pZB 8 (pZB 4 (pZB 2 qfw (pZB 3 zT2 zzz)) (pZB 6 (pZB 5 zq9 qos) (pZB 7 qz4 qp8))) (pZB 12 (pZB 10 (pZB 9 nP1 zzf) (pZB 11 xqm qpQ)) (pZB 14 (pZB 13 qp2 (pZL (pZQ xrI))) (pZB 15 qS0 nP8)))) (pZB 24 (pZB 20 (pZB 18 (pZB 17 zMP zB9) (pZB 19 zQe qfe)) (pZB 22 (pZB 21 xte (pZL (pZO (pZQ (pZA (pZC (-5) 9) (pZC (4) 12))) (pZQ (pZA (pZA zuU nPB) nPP))))) (pZB 23 (pZL (pZO (pZQ (pZA xue nPN)) (pZQ (pZA qtw nPN)))) (pZL (pZQ xqs))))) (pZB 28 (pZB 26 (pZB 25 nPf zGX) (pZB 27 (pZL xfA) (pZL (pZO (pZQ (pZA nPF nPO)) (pZQ quZ))))) (pZB 30 (pZB 29 zxr (pZL qt5)) (pZB 31 zAD (pZL qOL))))))
private theorem xdY (c:Int.Internal.Linear.Context) (h:present c qDA):False:=
 sumFalse c qDA
  (WD 21 (WD 24 (jI 132227 0x60c8) (jI 668301 0x70ca5f887ef1c017be62f19bc)) (WD 25 (jI 132229 0x1412824) (WD 24 (jI 132227 0x60c8) (WD 26 (jI 397967 0x11103003d4f62aad1b06c) (WD 27 (jI 799377 0x1461c70c9004dfbc734714b5598e028c) (WD 28 (jI 132227 0x418e) (WD 29 (jI 529041 0xb0f4411c928fa269e8ed00) (WD 30 (WD 22 (jI 533391 0x305bc304210fe70c92a25249e8) (WD 31 (jI 664464 0x8605bc5084d6f8830c89489489318) (jI 397966 0x1005e4a5df628ad1b06c))) (jI 394124 0xf48093e4836a028068)))))))))
  h (by decide +kernel)
private def qCi:=(pZB 17 (pZB 8 (pZB 4 xpQ (pZB 6 (pZB 5 (pZL (pZQ qIf)) (pZL (pZQ xAt))) xCr)) (pZB 12 (pZB 10 (pZB 9 (pZL (pZQ xNk)) qfa) (pZB 11 zzf qUE)) (pZB 14 (pZB 13 qVv qTw) (pZB 15 qUX (pZB 16 zMP qVr))))) (pZB 25 (pZB 21 (pZB 19 (pZB 18 zQe qfe) (pZB 20 nPy (pZL zSi))) (pZB 23 (pZB 22 (pZL xsp) xDz) (pZB 24 xut (pZL jTd)))) (pZB 29 (pZB 27 (pZB 26 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA xq1 (pZC (7) 6)) nPb) zCY) (pZC (-25) 9)) (pZC (-12) 10)) (pZC (-3) 12)) (pZC (18) 14)) (pZC (6) 15)))) nPf) (pZB 28 zHV (pZL qzn))) (pZB 31 (pZB 30 zAD zGX) (pZB 32 (pZL qAH) (pZB 33 (pZL jqy) qdP))))))
private def bKA:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 6 1 1
private theorem xdh (c:Int.Internal.Linear.Context) (h:present c qCi):False:=
 sumFalse c qCi
  (bKA 0xa972e5cb973a68e071180adec5683602e00184e3019fd000440020584037db224008120c0bf68e07260600ff803d6b246c1b00184a341dfd000440020584037db224008120c0bf78d09c05473ec5683602e00184e3019f6c89002048302fda3628806101f807eb60b02006138d06bdf3060c183a89fac10c166093ea1862d149e8008238f087e040b9e4c0833a8faa1428a2c8c18c00519c7847f097a018408a3dcad842a00184e341af46070dc80021a1ea10a84d30800a138f083e0c2050067830824019d21422e090008121c10f830820019d3da4200a884c840100e2c15f6c89002048302fe0ba05006782e824019dd3470388c056f62b41b017000c27180cfe8002200102c201bed912004090605f9a9658020241819f05d040033ae60b972e70b9a3a1c4602b7b15a0d80b8006138c067c7260600ff803d6b246c1b00184a341df6c89002048302fd83060d241024206014f027a5090508082d0298115e00310e442bf6c89002048302fe0c2050067830824019e0150809840527882409821c1eb810c31460030ce442afd000440020584037e0ba05006782e824019da3874388c056f62b41b017000c27180cf9a9658020241819fa000880040b0806fb6448010241817f061040033c1741000ce55)
  h (by decide +kernel)
private def qBA:=(pZB 20 (pZB 10 (pZB 5 (pZB 2 qfw (pZB 3 zT2 (pZB 4 zzz jk0))) (pZB 7 qSS (pZB 8 qos (pZB 9 qz4 qp8)))) (pZB 15 (pZB 12 (pZB 11 nP1 zzf) (pZB 13 xqm (pZB 14 qpQ qp2))) (pZB 17 (pZB 16 (pZL (pZQ xrI)) qS0) (pZB 18 nP8 (pZB 19 zMP zB9))))) (pZB 30 (pZB 25 (pZB 22 (pZB 21 qfe (pZL (pZQ (pZA qyD nPP)))) (pZB 23 (pZL (pZQ (pZA qtw nPN))) (pZB 24 (pZL (pZQ (pZA (pZA (pZA nPT nP4) zX7) nPN))) (pZL (pZQ (pZA jpN (pZC (-5) 15))))))) (pZB 27 (pZB 26 (pZL (pZQ xqs)) nPf) (pZB 28 (pZL qt5) (pZB 29 (pZL jHo) (pZL (pZO (pZQ (pZA (pZK 5) nPO)) (pZQ (pZA zBp nPC)))))))) (pZB 35 (pZB 32 (pZB 31 zKQ (pZL qAH)) (pZB 33 zxr (pZB 34 zGX qdP))) (pZB 37 (pZB 36 (pZL (pZO (pZQ (pZA nPU nPc)) (pZQ (pZA nPd nPh)))) (pZL xYR)) (pZB 38 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA zVJ nPa) nPb) nPQ) zER) nPK) (pZC (2) 14)) nPP)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPk nPW) nPV) nPE) nP2) nPD) (pZC (-2) 14)) nPN)))) (pZB 39 zAD zE5))))))
private theorem xpa (c:Int.Internal.Linear.Context) (h:present c qBA):False:=
 sumFalse c qBA
  (WD 26 (jI 132227 0x60ca) (WD 27 (WD 28 (WD 29 (WD 30 (jI 398471 0x158106814093) (WD 31 (WD 32 (jI 394124 0x612991a8a248405641) (WD 33 (jI 263051 0x133685011c0008b21) (jI 664466 0x8c1e036c609818beb0c7102128934fe61))) (jI 803473 0x219805585003c95f6c591160410932a9e22))) (jI 934545 0x79331c19c223c9fae1c797220e6357e81)) (jI 533135 0x488c20078bee35906657c0cc)) (WD 33 (WD 31 (WD 30 (jI 263303 0x9810581b3) (WD 29 (WD 34 (jI 803730 0x238f3c1920c04c0bc4c0c700c30005c64f4638) (jI 660368 0xec77a012c965507984a2582c3a5f62)) (WD 34 (WD 35 (WS 13 3 0x4119074820) (WD 36 (jI 918416 0x98098b21ea4218a1202022dd94e8487644b3d512) (jI 668808 0xa28c6180a2a0511c6))) (jI 926354 0x6f96684bec2525017a3ee305ee42b2ae803c6e)))) (jI 795280 0x5356803d798499447dc6b2152ad8f86e)) (WD 36 (WD 37 (jI 132231 0x788708442) (jI 398223 0x4157d89bcc25272a6300f8)) (WD 38 (WS 14 3 0x204c2120818) (WD 39 (WS 13 3 0x4139098824) (jI 529039 0x1e03381123b1420b8a60a4)))))))
  h (by decide +kernel)
theorem jxN
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (flat:g=4-> z=0-> u=0-> 2<=D/\(4<=n-> 6<=D)):
 0<=12*k+3*r-e-6*w-3*g+25*i-7*b-18*v+a-(a%2)+2*(1*D)+2*(g-g%8):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= (-b)+i:=by clear*-bi;omega
  have f2:0 <= 1+(-e):=by clear*-eu;omega
  have f3:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f4:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f5:0 <= r:=by clear*-rn;omega
  have f6:0 <= i+k:=by clear*-ki;omega
  have f7:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f8:0 <= a:=by clear*-an;omega
  have f9:0 <= (-4)*(z/4)+z:=by clear*-zd;omega
  have f10:0 <= (4)*(z/4)+(-z):=by clear*-zd;omega
  have f11:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f12:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f13:0 <= D+(-2)*(u/2)+u:=by clear*-lo;omega
  have f14:0 <= 1+(2)*(u/2)+(-u):=wfD _
  have f15:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f16:0 <= 7+(8)*(g/8)+(-g):=zCc _
  have f17:0 <= g:=by clear*-g0;omega
  have f18:0 <= (-g):=by clear*-g0;omega
  have f19:0 <= i+r+(-w):=by clear*-wi;omega
  have f20:0 <= (-1)+(-2)*(a/2)+(-2)*D+(-16)*(g/8)+(7)*b+e+(3)*g+(-25)*i+(-12)*k+(-3)*r+(18)*v+(6)*w:=by clear*-bad g0;omega
  have f21:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f22:(0 <= (-1)+(-(g/8))\/0 <= (g/8)):=weD _
  have f23:(0 <= (-1)+(-((r-e)/2))\/0 <= ((r-e)/2)):=weD _
  have f24:(0 <= (-1)+(-D)\/0 <= D):=weD _
  have f25:(0 <= (-k)\/0 <= (-1)+k):=wdz _
  have f26:(0 <= (u/2)+(-2)*(z/4)\/0 <= (-1)+(-(u/2))+(2)*(z/4)):=by clear*-;omega
  exact xhV (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/8)) (pZL ((r-e)/2)))) (pZB 6 (pZB 5 (pZL (u/2)) (pZL (z/4))) (pZB 7 (pZL a) (pZL b)))) (pZB 12 (pZB 10 (pZB 9 (pZL e) (pZL g)) (pZB 11 (pZL i) (pZL k))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19⟩⟩⟩,⟨⟨f20,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,f26⟩⟩⟩⟩⟩
 ·have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-e):=by clear*-eu;omega
  have f5:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f6:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f7:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f8:0 <= a:=by clear*-an;omega
  have f9:0 <= z:=by clear*-zn;omega
  have f10:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f11:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f12:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f13:0 <= D+(-2)*(u/2)+u:=by clear*-lo;omega
  have f14:0 <= 1+(2)*(u/2)+(-u):=wfD _
  have f15:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f16:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f17:0 <= (-4)+g:=by clear*-ge gd;omega
  have f18:0 <= (-1)+(g/4):=by clear*-ge gd;omega
  have f19:0 <= (-z):=by clear*-zz;omega
  have f20:0 <= (-g)+r:=by clear*-far;omega
  have f21:(0 <= (-5)*g+(4)*r\/0 <= (-2)*g+r+w):=by clear*-far;omega
  have f22:(0 <= i+r+(-w)\/0 <= a+(2)*g+(-r)+(-w)):=by clear*-far;omega
  have f23:0 <= (-1)+(-2)*(a/2)+(-2)*D+(-16)*(g/8)+(7)*b+e+(3)*g+(-25)*i+(-12)*k+(-3)*r+(18)*v+(6)*w:=by clear*-bad ge;omega
  have f24:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f25:(0 <= 1+(-((r-e)/2))\/0 <= (-2)+((r-e)/2)):=wc0 1 (-2) _ rfl
  have f26:(0 <= 3+(-w)\/0 <= (-4)+w):=wc0 3 (-4) _ rfl
  have f27:(0 <= 1+(-u)\/0 <= (-2)+u):=wc0 1 (-2) _ rfl
  have f28:(0 <= (-(u/2))\/0 <= (-1)+(u/2)):=wdz _
  have f29:(0 <= 2+(-k)\/0 <= (-3)+k):=wc0 2 (-3) _ rfl
  have f30:(0 <= 1+(-(g/4))\/0 <= (-2)+(g/4)):=wc0 1 (-2) _ rfl
  have f31:(0 <= (-(a/2))\/0 <= (-1)+(a/2)):=wdz _
  exact xdY (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL (u/2))) (pZB 7 (pZL a) (pZL b)))) (pZB 12 (pZB 10 (pZB 9 (pZL e) (pZL g)) (pZB 11 (pZL i) (pZL k))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,f27⟩⟩,⟨⟨f28,f29⟩,⟨f30,f31⟩⟩⟩⟩⟩
 ·have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-e):=by clear*-eu;omega
  have f5:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f6:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f7:0 <= r:=by clear*-rn;omega
  have f8:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f9:0 <= a:=by clear*-an;omega
  have f10:0 <= z:=by clear*-zn;omega
  have f11:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f12:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f13:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f14:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f15:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f16:0 <= (-4)+g:=by clear*-ge gd;omega
  have f17:0 <= (-1)+(g/4):=by clear*-ge gd;omega
  have f18:0 <= (-z):=by clear*-zz;omega
  have f19:0 <= u:=by clear*-near;omega
  have f20:0 <= (-u):=by clear*-near;omega
  have f21:(0 <= (-a)+(-2)*g+n+r+w\/0 <= (-2)*g+i+(2)*n+r):=by clear*-near;omega
  have f22:0 <= D+(-g)+i+r:=by clear*-near;omega
  have f23:(0 <= 3+(-g)\/(0 <= (-5)+g\/(0 <= (-1)+z\/(0 <= (-1)+(-z)\/(0 <= 3+(-n)\/0 <= (-6)+D))))):=by clear*-flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f24:(0 <= 3+(-g)\/(0 <= (-5)+g\/(0 <= (-1)+z\/(0 <= (-1)+(-z)\/0 <= (-2)+D)))):=by clear*-flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f25:0 <= (-1)+(-2)*(a/2)+(-2)*D+(-16)*(g/8)+(7)*b+e+(3)*g+(-25)*i+(-12)*k+(-3)*r+(18)*v+(6)*w:=by clear*-bad ge;omega
  have f26:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f27:(0 <= (-i)\/0 <= (-1)+i):=wdz _
  have f28:(0 <= (-1)+(-((r-e)/2))\/0 <= ((r-e)/2)):=weD _
  have f29:(0 <= 1+(-(g/4))\/0 <= (-2)+(g/4)):=wc0 1 (-2) _ rfl
  have f30:(0 <= 1+(-((r-e)/2))\/0 <= (-2)+((r-e)/2)):=wc0 1 (-2) _ rfl
  have f31:(0 <= (-k)\/0 <= (-1)+k):=wdz _
  have f32:(0 <= 1+(-w)\/0 <= (-2)+w):=wc0 1 (-2) _ rfl
  have f33:(0 <= (-v)\/0 <= (-1)+v):=wdz _
  exact xdh (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL a)) (pZB 7 (pZL b) (pZL e)))) (pZB 12 (pZB 10 (pZB 9 (pZL g) (pZL i)) (pZB 11 (pZL k) (pZL n))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩,⟨⟨⟨f25,f26⟩,⟨f27,f28⟩⟩,⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩⟩⟩⟩
 ·have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f5:0 <= e:=by clear*-en;omega
  have f6:0 <= 1+(-e):=by clear*-eu;omega
  have f7:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f8:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f9:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f10:0 <= a:=by clear*-an;omega
  have f11:0 <= z:=by clear*-zn;omega
  have f12:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f13:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f14:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f15:0 <= D+(-2)*(u/2)+u:=by clear*-lo;omega
  have f16:0 <= 1+(2)*(u/2)+(-u):=wfD _
  have f17:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f18:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f19:0 <= (-4)+g:=by clear*-ge gd;omega
  have f20:0 <= (-z):=by clear*-zz;omega
  have f21:0 <= (-a)+(-2)*g+r+w:=by clear*-high;omega
  have f22:0 <= a+(2)*g+(-r)+(-w):=by clear*-high;omega
  have f23:0 <= i+(2)*r+(-4)*v+(-w):=by clear*-high;omega
  have f24:0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear*-high;omega
  have f25:0 <= (-1)+(-2)*(a/2)+(-2)*D+(-16)*(g/8)+(7)*b+e+(3)*g+(-25)*i+(-12)*k+(-3)*r+(18)*v+(6)*w:=by clear*-bad ge;omega
  have f26:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f27:(0 <= 2+(-k)\/0 <= (-3)+k):=wc0 2 (-3) _ rfl
  have f28:(0 <= 4+(-r)\/0 <= (-5)+r):=wc0 4 (-5) _ rfl
  have f29:(0 <= 5+(-u)\/0 <= (-6)+u):=wc0 5 (-6) _ rfl
  have f30:(0 <= 2+(-r)\/0 <= (-3)+r):=wc0 2 (-3) _ rfl
  have f31:(0 <= (-i)\/0 <= (-1)+i):=wdz _
  have f32:(0 <= (-(u/2))\/0 <= (-1)+(u/2)):=wdz _
  have f33:(0 <= 1+(-((r-e)/2))\/0 <= (-2)+((r-e)/2)):=wc0 1 (-2) _ rfl
  have f34:(0 <= (-v)\/0 <= (-1)+v):=wdz _
  have f35:(0 <= 2+(-(u/2))\/0 <= (-3)+(u/2)):=wc0 2 (-3) _ rfl
  have f36:(0 <= 4+(-g)\/0 <= (-5)+g):=wc0 4 (-5) _ rfl
  have f37:(0 <= (-1)+(-(a/2))+((r-e)/2)+b+(-g)+(-2)*i+(-k)+(2)*v+w\/0 <= (a/2)+(-((r-e)/2))+(-b)+g+(2)*i+k+(-2)*v+(-w)):=by clear*-;omega
  have f38:(0 <= 1+(-(g/4))\/0 <= (-2)+(g/4)):=wc0 1 (-2) _ rfl
  have f39:(0 <= (-(g/8))\/0 <= (-1)+(g/8)):=wdz _
  exact xpa (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL (u/2))) (pZB 7 (pZL a) (pZL b)))) (pZB 12 (pZB 10 (pZB 9 (pZL e) (pZL g)) (pZB 11 (pZL i) (pZL k))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨f27,⟨f28,f29⟩⟩⟩⟩,⟨⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩,⟨⟨f35,f36⟩,⟨f37,⟨f38,f39⟩⟩⟩⟩⟩⟩
private def qCV:=(pZB 23 (pZB 11 (pZB 5 (pZB 2 (pZB 1 zBs nPv) (pZB 3 xnn (pZB 4 nPz qy5))) (pZB 8 (pZB 6 zEy (pZB 7 zq9 (pZL (pZQ (pZA (pZA zFo nPH) nPC))))) (pZB 9 (pZL (pZQ (pZA (pZA zGf nPI) nPO))) (pZB 10 nPy jjw)))) (pZB 17 (pZB 14 (pZB 12 qUu (pZB 13 nP1 (pZL (pZQ (pZA zFH nPj))))) (pZB 15 (pZL (pZQ (pZA (pZC (4) 5) nPl))) (pZB 16 qGT qPQ))) (pZB 20 (pZB 18 nP8 (pZB 19 (pZL (pZQ (pZA (pZA nPX (pZC (4) 4)) nPM))) (pZL (pZQ (pZA (pZA (pZK 7) (pZC (8) 1)) nPQ))))) (pZB 21 (pZL (pZO (pZQ (pZA (pZA nPu nPC) qe6)) (pZQ (pZA (pZA (pZA (pZA nPH nPE) nPD) nPC) nPJ)))) (pZB 22 nP9 (pZL zz3)))))) (pZB 34 (pZB 28 (pZB 25 (pZB 24 (pZL (pZO (pZQ nPR) (pZQ (pZA nPB nPR)))) (pZL (pZO zvy (pZQ quZ)))) (pZB 26 (pZL (pZQ (pZA (pZA qAd nPI) nPM))) (pZB 27 (pZL (pZQ (pZA (pZA (pZA nPF qgV) nPH) nPL))) qU6))) (pZB 31 (pZB 29 (pZL (pZO (pZQ (pZA (pZA nPA (pZC (-4) 4)) nPL)) (pZQ nPT))) (pZB 30 (pZL (pZO (pZQ (pZA (pZA nPU (pZC (4) 4)) nPM)) (pZQ (pZA nPF nPT)))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA zo4 (pZC (-16) 1)) (pZC (7) 7)) zCY) zIb) (pZC (-6) 10)) (pZC (-24) 11)) (pZC (-8) 12)) qSx) (pZC (16) 15)) zM2))))) (pZB 32 zWq (pZB 33 (pZL qpp) nPf)))) (pZB 40 (pZB 37 (pZB 35 (pZL jBw) (pZB 36 (pZL (pZO (pZQ (pZA qze (pZV 2))) (pZQ (pZA nPp (pZD 2))))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA xGm nP7) zwH) nPI) zSr) qEG) zyt)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZD 2) nPx) zux) nPH) nPu) nP4) zUW)))))) (pZB 38 (pZL (pZO (pZQ (pZA (pZA qfC (pZC (-3) 4)) nPL)) (pZQ (pZA (pZA qUY (pZC (3) 4)) nPM)))) (pZB 39 (pZL qUT) (pZL (pZO (pZQ (pZA (pZA (pZA qze nPD) nPB) zUW)) (pZQ (pZA (pZA (pZA nPp nPK) nPG) zyt))))))) (pZB 43 (pZB 41 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPp nPo) nPc) nPK) nPG) nPP)) (pZQ (pZA (pZA (pZA (pZA (pZA qze nPg) nPh) nPD) nPB) nPN)))) (pZB 42 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPA nPg) (pZC (-3) 5)) zSr) nPO) nPL) nPR)) (pZQ (pZA (pZA (pZA (pZA (pZA nPo (pZC (3) 5)) nPu) nPC) nPM) nPJ)))) ztM)) (pZB 44 (pZL (pZO (pZQ (pZA nPa nPc)) (pZQ (pZA zJd nPh)))) (pZB 45 qeV (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA zPk nPa) nPc) nPQ) nPK) nPG) nPP)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA qy3 nPW) nPh) nPE) nPD) nPB) nPN))))))))))
private def bKB:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem qZv (c:Int.Internal.Linear.Context) (h:present c qCV):False:=
 sumFalse c qCV
  (WD 28 (WD 31 (jI 398723 0x7a4093) (WD 32 (jI 132484 0xd80046) (WD 33 (WS 13 3 0x4109044818) (WD 23 (bKB 0x2209043f004b4d5921c1880041245036ec1d087e0016891d5921c1880041245036f188e63c11800816140f7914255683abcab17c230248427440180136b06c11c1423d1a201063910c9e6289d3a5c46cb0292a008e8a49c4fa41f0014471c123d8b57e01ffc5a311218411ac1c4231f2b4b8dd4c45f27d2b90020a7221abe0a4e10d0060902802024502cefaf04f804a80b9301dc131c001007180fbce7a71ae6290023844315a058006138e079c774924056324067531800180e2c1b74e616e1852451984be83071b71b30800a338f095c9cbe2048074964958057ccf90a200288e342371b67801fc450040386049f29088022840081220117752235051fc5050f0211670f2f238727a209742e0014072013bff14243c08459c3cac861c9e902dd0b800501c804ef5a3ad36001117a0015600ce0a0604c204d4880310e442a750bad26f6a1071c73c74484808e010471a103aeb44d6a10734f1d20002380411c603ae99456005ec02be6929431001047160ebe5211004508010244022f22528acd7a8e2226038bf8195cb61307b239475f14088f6401ca722183d08d48fcc08c4082a00f0a4a9a24d0a60988028ce40257987827c0255e5c980ae0c131c001007180fb902529a4242082a34973d00850683100519c804ae3af09268048a48e796033898c000c071e10b8b968c5040e1c38f0e84a8041245838f30f0428f0095793220339463800200e301f78d4aa568f4b9e24578054109f101b11245212c59e200c33910a9f3c30d28304b1f008e4165f138c0f2396923480394e402c7a10c121ca21244be0213525c1c06423ca8aa842be401c072017bcead60240029abcf0c91c0e600c29180db9e73c51b9870c848030a4482ce715b761a19262063600c07160c3f56bc6674d909c400301c502cf3a811c2bb2f1e02404a3010e100da0608c55a3100721c8056e46006c8a0040b0a07b8ee92480ac6480cea63000301c5836f9e1920c0080b08073e5211004508010244022e4f) (bKB 0x4412087e00969ab2438310008248a06de3302398f046002058503de4509c636b6830007e1205c00807160c3a874c4a4118015804e2a022898c000c07200fbcc3c13e012af2e4c05706098e0008038c07deb09daf48b001069806d06322e186000519c7846f48fcc08c4082a00f0a4a9a24d0a60988028ce40257204a53484841054692e7a010a0d06200a3390095e61e0851e012af264406728c7000401c603ef52b7ddea086012e67963a8093c34a400411c8044f9e1869418258f804720b2f89c60791cb491a401ca720163acfce882212ce5b63a88d2000411c703cea2756c930039c4081108004048a059f39e20d704204704010122816770addcc1846124293006138c061e756c930039c4081108004048a059cf39e28dcc386424018522416738adbb0d0c931031b006038b061d6510642899a362c401812241777499456005ec02be6929431001047160ebc8a16943f013c982146820e28e5f2d38f5847ca92f400619c8056e27c04f5f080791c262bf37c912633109dc93cb59a3001ca720193a793c7c20240605186f809ecfa214400519c704ae46006c8a0040b0a07be5211004508010244022e31))))) (bKB 0x427d5201420987c00ad75634a4188004124583afb0008c0040b0806b9210fc00ad75614b41880041245036ef4812600c2b0606ba08482240c015e09))
  h (by decide +kernel)
private def qEC:=(pZB 28 (pZB 14 (pZB 7 (pZB 3 (pZB 1 zBs (pZB 2 nPv xnn)) (pZB 5 (pZB 4 nPz qy5) qSS)) (pZB 10 (pZB 8 jh9 (pZB 9 jg9 qUu)) jzC)) (pZB 21 (pZB 17 (pZB 15 qGT (pZB 16 qPQ nP8)) (pZB 19 (pZB 18 xcV qVT) (pZB 20 zJR (pZL (pZO (pZQ (pZA (pZA nPD nPC) nPJ)) (pZO (pZQ (pZA (pZA (pZA (pZA nPH zpb) nPu) nPC) qe6)) (pZQ (pZA (pZA (pZA jf4 (pZC (10) 11)) (pZC (8) 13)) (pZC (-10) 16))))))))) (pZB 24 (pZB 22 zB9 (pZB 23 zLk zMs)) (pZB 26 (pZB 25 qz7 (pZL (pZQ (pZA nPQ nPC)))) (pZB 27 (pZL (pZO (pZQ (pZA (pZA zuU nPC) nPR)) (pZQ (pZA (pZA zuU nPD) nPC)))) jkx))))) (pZB 42 (pZB 35 (pZB 31 (pZB 29 FeZ (pZB 30 qU6 (pZL Fcw))) (pZB 33 (pZB 32 (pZL jZY) jXV) (pZB 34 nPf qoP))) (pZB 38 (pZB 36 (pZL Xc6) (pZB 37 zFM ztM)) (pZB 40 (pZB 39 zzk (pZL jRh)) (pZB 41 qef (pZL jUJ))))) (pZB 49 (pZB 45 (pZB 43 zKQ (pZB 44 zxr (pZL (pZO (pZQ (pZA (pZK 6) nPJ)) (pZQ (pZA zv8 nPR)))))) (pZB 47 (pZB 46 (pZL jHo) qeV) (pZB 48 (pZL (pZO (pZQ (pZA (pZA (pZA nPW (pZC (3) 5)) nPI) nPM)) (pZQ (pZA (pZA (pZA qTp (pZC (-3) 5)) nPH) nPL)))) zQc))) (pZB 52 (pZB 50 (pZL (pZO (pZQ (pZA nPq nPJ)) (pZQ (pZA nPs nPR)))) (pZB 51 (pZL (pZO (pZQ (pZA (pZA (pZA nPS (pZC (3) 4)) nPc) nPL)) (pZQ (pZA (pZA (pZA nPF (pZC (-3) 4)) nPh) nPM)))) (pZL (pZO zKI (pZQ zJd))))) (pZB 54 (pZB 53 (pZL jLi) (pZL (pZO (pZQ (pZA (pZA (pZA (pZK 6) nPo) zxA) nPc)) (pZQ (pZA (pZA (pZA zv8 nPg) zEc) nPh))))) (pZB 55 (pZL (pZO (pZQ (pZA (pZK 5) nPG)) (pZQ (pZA zBp nPB)))) (pZL qDZ)))))))
private def bKC:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),(WS 13 3),(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 6 1 2
private theorem qXR (c:Int.Internal.Linear.Context) (h:present c qEC):False:=
 sumFalse c qEC
  (WD 26 (WD 30 (WD 31 (WS 12 2 0x83e82a) (WD 31 (WD 33 (WS 13 3 0x4109040814) (WD 34 (WS 14 3 0x204420f881a) (jI 533387 0xb84025b4d7e0b28e188))) (WD 33 (WS 13 3 0x4109040814) (WD 35 (WD 36 (WD 31 (WD 37 (jI 668560 0x8cf64800e3497959e9c08f1e0ec7c81) (WD 40 (jI 263557 0x62019c492) (WS 14 3 0x205020f883c))) (bKC 0x7cf84005d4b85f53ca386200208e2c1afd09982c04f8c4025b55f53c64880208e2c1cf9b06602300102c281ffa52a221c1818230020243021f9d6ab60b19355cbdb3728509fc4c610ec0278a5cf048084ea27c4e4284e738a1ea0910b00020c7241cfcfe31360b809f4b78200aa1f1ca873e27ee4c300030ce482efbf8c482e033f0200aa26392e39f16a0a8e15400519c9059f6012218030408086004058905ffa85914060d6ed65068c20f0580c1602018891a137f7c22b1801016100efa8508c67c13dc459e120411dc0813d51d6088a302001c891c16fca17c39c8af02002a820e5e544c1640028d23825f8b6f818030b0780c0202158151052079a04f4d1700050249061f2124408039444890a6004058a067fda40b8c0080b08077ef6839b365f135c0802abcf9f16a651f3860800c33900a3e4261dcb12360104b0a097f7c22b1801016100ef9b06602300102c281ff1929d84e04015009fc21c0631109f3860800c33900a7f73266c192384d03020e28228200809180cfcd833011800816140ffde39af9108a5d9010f4a8a0a351080519c6847fed205c6004058403bf7aa60c55942858279e8f7ce82fabfc93e9093a3752803f00e538d0a7f438d1be505d5f89d24946aa007e014671a117d4330bc0e19bd8097014022444c398b205ce612d4245080418e4834fe4cccf94409240080b0a087c4005019029c420980100e2817ff6902e300202c201df471363e0bf6fd35ab8140451139dcee7715aa6ca0b2800e53920cfe6c19808c0040b0a07fc69137311004f061865965b9840208e3420fef8456300202c201dfb4ea4690054a1f0a3c033a13e70c10018671a11fee5e30824b8580be043042bb007f008238b07ffbe1158c0080b08077dfbf8c69001c6932b8de79f12c8f0c20028ce4026fd4ad6142825520b1fc9d016f800a048705fe4b04373216b000c290e09fe803e5a000812180efdc3f2fdd5640150e4641f1c4a9e7c48057c28400619c885bf1f0bc9ca28045b41f878cf047214d30800a239109ff0c661008e2084a52e42008071a0d7f4832b1401016100ef99ee3c1d9200a8119177c09cf0337cb8f01d83e4080719c9061f83e83c018e5d)) (jI 668561 0x1f8ec90054782f2b3d3811e3c1d39a7c81)) (WD 34 (jI 533389 0x261e10097147dcf14b42188) (jI 533387 0xb84025b4d7e0b28e188)))))) (bKC 0x853a30b2802b8abea78c90c400411c5835fc1110e0c0c118010121810fe6a92a6849c0400569d4ccc510860002012301ffd6514944293f33f75b5cf048082e8ce69f1390a139ce287a82442c000831c906ff1b8fcbf6ed6f0400d1e67c72a1cf89fb930c000c33920b3fb9409fe8402bea5cf048082eaa7c4e4284e338ce287a82442c000831c886ffff1b015e96f0400d53e3950e3c789fb930c000c33910afefe2ab87dd2e0400d264fce8c18b3098610014672414fc53fb1ae0400d57c725c71e3c5a84c300028ce4427f9f0bc95608025c01f878cf087008e698400511c8051f7e1782001a162440018382078d9796110100a34900a7ee5f049e06023642fe820e22302e66083e0010092214fcd833011800816140ff928802ad1b852e0279a2646000401c603ff4109040814029e1d)) (jI 394124 0xaa939e82280693458))
  h (by decide +kernel)
private def qBb:=(pZB 17 (pZB 8 (pZB 4 (pZB 2 (pZB 1 nP9 qfa) (pZB 3 (pZL (pZQ (pZA nPc nPE))) zzz)) (pZB 6 (pZB 5 (pZL zNl) (pZL (pZQ (pZA (pZA nP7 nPi) nPB)))) (pZB 7 (pZL (pZQ (pZA (pZA nPx nPe) nPG))) zNg))) (pZB 12 (pZB 10 (pZB 9 (pZL (pZQ (pZA (pZA (pZA (pZA nPc zFl) nP2) zX7) nPN))) (pZL zKI)) (pZB 11 zzf (pZL (pZQ (pZA qe5 nPV))))) (pZB 14 (pZB 13 qVv qTw) (pZB 15 VCt (pZB 16 zJR (pZL (pZQ (pZA nPm nPb)))))))) (pZB 26 (pZB 21 (pZB 19 (pZB 18 zLk qfe) (pZB 20 nPy (pZL zSi))) (pZB 23 (pZB 22 (pZL qpY) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPW zVl) nPD) nPB) nPP)) (pZQ (pZA (pZA (pZA zVl nPE) nPu) nPB))))) (pZB 24 (pZL (pZQ (pZA (pZA nPU nPI) nPK))) (pZB 25 (pZL (pZO qUU (pZQ (pZA nPd nPI)))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA zo4 qpO) (pZC (7) 5)) (pZC (3) 6)) qz3) (pZC (-6) 8)) (pZC (-24) 9)) (pZC (-8) 10)) (pZC (-5) 12)) (pZC (16) 14)) zPw))))))) (pZB 30 (pZB 28 (pZB 27 (pZL jRc) zQc) (pZB 29 nPf (pZL Fdt))) (pZB 32 (pZB 31 (pZL (pZO (pZQ (pZA nPq nPV)) (pZQ (pZA nPs nPb)))) zEz) (pZB 33 zE5 (pZB 34 ztM zPO))))))
private theorem xdQ (c:Int.Internal.Linear.Context) (h:present c qBb):False:=
 sumFalse c qBb
  (WD 22 (WD 26 (jI 393873 0x806957739c0b598a00f47030) (WD 27 (jI 132484 0x813044) (WD 28 (jI 132227 0x7489) (WD 29 (jI 533138 0x2221685642200e1e85307d1fa1) (WD 30 (WD 31 (jI 668561 0x14603222b881821d07d406102075a318) (jI 529293 0x108c2642b2baf723a4a2988)) (jI 668561 0x14203222b8818223ea03081039d1a318)))))) (WD 24 (WD 32 (jI 525198 0x1f00b0a2238d0e02003265892) (WD 28 (jI 132227 0x7489) (WD 33 (jI 533388 0x34481984c78587ece1870) (jI 394124 0x22b28160ce7e692470)))) (WD 28 (jI 132227 0x7489) (WD 34 (jI 132484 0xe80044) (jI 394125 0x2d2806081bb298052478)))))
  h (by decide +kernel)
private def qBN:=(pZB 33 (pZB 16 (pZB 8 (pZB 4 (pZB 2 (pZB 1 zBs nPv) (pZB 3 xnn nPz)) (pZB 6 (pZB 5 qy5 zq9) (pZB 7 jh9 jg9))) (pZB 12 (pZB 10 (pZB 9 qUu nP1) (pZB 11 qjB xt3)) (pZB 14 (pZB 13 qeI qGT) (pZB 15 qPQ nP8)))) (pZB 24 (pZB 20 (pZB 18 (pZB 17 xcV qVT) (pZB 19 zJR zB9)) (pZB 22 (pZB 21 zMs qz7) (pZB 23 (pZL (pZQ (pZA (pZA xgh nPC) nPR))) (pZL (pZQ (pZA (pZA (pZA nPe zpb) nPO) nPJ)))))) (pZB 28 (pZB 26 (pZB 25 FnL (pZL (pZQ (pZA (pZA (pZA jIs (pZC (5) 11)) (pZC (4) 13)) (pZC (-5) 16))))) (pZB 27 (pZL (pZO zvy qUW)) jkx)) (pZB 30 (pZB 29 FeZ qU6) (pZB 31 (pZL Fcw) (pZB 32 (pZL jZY) jXV)))))) (pZB 50 (pZB 41 (pZB 37 (pZB 35 (pZB 34 (pZL qUT) nPf) (pZB 36 qoP jYt)) (pZB 39 (pZB 38 (pZL (pZO (pZQ (pZA (pZK 14) nPM)) (pZQ (pZA (pZN (pZK 15)) nPL)))) (pZL Xc6)) (pZB 40 (pZL (pZO (pZQ (pZA nPm nPW)) (pZQ (pZA nPX nPa)))) (pZL (pZO (pZQ (pZA (pZK 11) nPJ)) (pZQ (pZA (pZN (pZK 12)) nPR))))))) (pZB 45 (pZB 43 (pZB 42 (pZL (pZO (pZQ (pZA zPk (pZV 2))) (pZQ (pZA qy3 (pZD 2))))) (pZL (pZO (pZQ (pZA (pZK 9) nPO)) (pZQ (pZA (pZN (pZK 10)) nPC))))) (pZB 44 (pZL (pZO (pZQ (pZA nPX nPo)) (pZQ (pZA nPm nPg)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZK 11) nPb) nPE) zSr) nPO) nPM)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZN (pZK 12)) nPV) nPQ) nPu) nPC) nPL)))))) (pZB 47 (pZB 46 (pZL qSI) (pZL jUJ)) (pZB 48 (pZL (pZO (pZQ (pZA (pZK 8) nPO)) (pZQ (pZA (pZN (pZK 9)) nPC)))) (pZB 49 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA qRF zGf) nPI) zuU) nPK) nPB) zPr) (pZC (2) 16))) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPZ zFo) nPH) zpb) nPD) nPG) zGv) qe6)))) (pZL (pZO (pZQ (pZA (pZK 12) nPQ)) (pZQ (pZA qzu nPE))))))))) (pZB 58 (pZB 54 (pZB 52 (pZB 51 zEz ztM) (pZB 53 (pZL (pZO (pZQ (pZA nPs nPW)) (pZQ (pZA nPq nPa)))) (pZL (pZO (pZQ (pZA (pZK 17) nPJ)) (pZQ (pZA (pZN (pZK 18)) nPR)))))) (pZB 56 (pZB 55 (pZL (pZO (pZQ (pZA nPq nPo)) (pZQ (pZA nPs nPg)))) (pZL (pZO (pZQ (pZA zBp nPW)) (pZQ (pZA (pZK 5) nPa))))) (pZB 57 zzk qdP))) (pZB 62 (pZB 60 (pZB 59 zQc (pZL qzn)) (pZB 61 qef (pZL jBw))) (pZB 64 (pZB 63 (pZL jLi) FMA) (pZB 65 (pZL (pZO (pZQ (pZA (pZA (pZA nPS nPW) nPc) nPI)) (pZQ (pZA (pZA (pZA nPF nPa) nPh) nPH)))) (pZB 66 zKQ (pZL (pZO (pZQ (pZA nPS nPW)) (pZQ (pZA nPF nPa)))))))))))
private def bKD:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),(WS 13 3),(WS 14 3),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 7 1 2
private theorem xd5 (c:Int.Internal.Linear.Context) (h:present c qBN):False:=
 sumFalse c qBN
  (WD 30 (WD 31 (WS 12 2 0x83e826) (WD 31 (bKD 0x1111921293b0892a1401016100efa92b2c2d2e2f30312a36373c4e04f96628ca91df102ca10325300e079c400511c9059ff029ce65713498c7ee27506a39f869e8008139109ff2d1010a0040d08077d91ba1a60be6e17296807f31491dc155ba4a2ff651999e629c2080414e4839fb334352a1fcb3908150f201f27010f000712a2f8808051a48857f34834864018e66a27f340239103c293ec0f1e7c49024786100146724167c5f1846aac03f110250b3c141b1b3b112458e1880310e442ef9ac7e1fa3601f9105439992078f3e2482c7185800619c905df7e2c5c33c067112f16026c024664dd081993305c1c000e43920cbfc0f02a681807045a161a000c09180e7c510fc3f3ac047220a8733240f1e7c49026aa38c2c0030ce4c31fb7820b46180202c2821f1f82562ba9ca2116200ae7d0b641000a238e093e84cd03d504401040118314000c091a0f7cce5797ea79220a8734260f5e5460b32a4e7188030ce482dfff33e38992f1240162232b23e42148dc212e400621c8859f4c4e50525426ba514519288ef84289040ca54b0e38800a33910a3e384fa7f5fa241297004ec023724e38b0ea8f90201c8522177c7c02b6884b8005fcf18b085e00208e3420f9159f94425e4033a18c70c400411c603df6110188830040585043e2bbe3782412802706002bd300c2b58b1c24018851e157d04842320900a79023107c40c0177411103c812029e35) (WD 38 (bKD 0x11109e1d8f8f8fa7031d84020bb890a83f2031810392aa8c60028ce442afb07b0654280202c2821f83e83c018f07d03c1078055cf8f971d14be96037846fd109494012c0204e2c1cf9f09810ffb2100b9518f0a49041880041246045f463d2bd1e0904a009c1800af4c0305698a8e1200e428f0aff00cdb2983360080b08077d91c1737029fe500974189e825b85641c80208e3c24fc1421c0db00dddc07f8508610538030a4603df27e01fe6c3007fffa109d09c8a11053e2719c8409c527593885d001063920f3f89002d01fe13400788200809160d7c6808c18dec7aacf01080940e4b0f81c2e3709ba989b04840039124c37ff18505c2802034201ff7a46b6ea010a210141400083006058a06fec1007cc9b75b6dd0d1d5ab84b011e1b0b6221a4898256ab8c9505b4cd70204024c9221efcd20d21900638fc9ac4fc1cdedd9e02100281c7e2b1385c6e1374394609080072249871f6242ba031347006058604ffc614170a0080d0807fd91c1f04e1011a2db029ffe84274ca110a719c8409c5270624f98880418e4437fa40c222da4406fbed123d590b2626d113c3100619c7853f4c03c4ee7a0d5c54c0414d0b500c048a083f1860b180140a968870a0146b100d7dcd785d91e02101290c1ea276a1304a40039123427fd049e0854880498030a4382bf6f04168c30040585043f07d078031dec106220c010161410f8c0afe002b892310029680201c5837f7074f3a057c202bc017d9024ba912006138f083eec78981eea44ba92100092d103482010471c117f040639b05440d04420091149840288e3821f8808fa8d04c800020e208020245837f411103c812029e45) (bKD 0x110f8f8fbb882f047f6407300b853e00184e3c1dfa42e2829402713816e5e4bd479512041233490011d4541420392c144a400721c906bf66d94c19b004058403beb0b4a8282e44154020fa9200d1821e000c091c107cd63f0fd1b00fc882a1ccc903c79f1241638c2c0030ce482efcb382569394422c05f2685b20800511c6843f24b0dcb3c5811d080410023430c0008248f08ffc614170a0080d0807fc7c02b6884b8005fcf18b085e00208e3420f9159f94425e4033a18c70c400411c603df6e06168c30040585043e267e5109601fa5fb9e29484310010471a10fe0fa0f0063a77450118f20057c214482064a6a071c400519c8851f411103c812029e1d)))) (WD 61 (jI 398471 0xa093c10a910093) (WD 64 (jI 263812 0xe30a0b85) (bKD 0xf10488ed167031d8915d448541f9018c081c95546300146722157cf8f8f9d1f2130c8854140101a100ffa3242b3808f10dd08fec80e60170a7c00309c7841f2df310aec6019e070139782968008138e087e8242119048053d7f807fac05bc9f42c638df23001805894717c6f90b0be255eb53a631c0051ce4841fa32035fe1105601fc6f88a0840950e08b400411c804ff847e702312b02df9218d14277a42438915caad13a800a33920b7ecc28cfc31ed00ff9e80545d2c7c1c5c801c4de98b6121001c872419fc71488f1301fe7a035989f5c8117a45e1420030ce3c2afe1908308818020342823f707d66c0af12056a106f45015304c32008038f093ec91860b180140a968870a0146b100d7e1170f8f8d20d219006389c33a02fe202d921f633e12224808514698400509c9059f6242ba031347006058604fee033dbf1014a1000c36a00c29180dfd0aadc828211c018161813f8fc03f6e05f9103479992078f3e24809b244c7185800619c9063f7b04188830040585043e8c90ace023c437423fb2039805c29f000c271e107cb7cc42bb1806781c04e5e0a5a00204e3821fa090846412014f204620f881802ef07d04c031d04440f20480a7a21f1f2326077fe0881a00fe1f6a301148105a4880519c704ff3e423e3e1ec01ae880b011f2587d4b07a87e41008238e097ecdb2983360080b08077d71d1747c636a47eb808406859d878d858f85127c404028d2482efa8cac3801034201bf6e06168c30040585043ee4b8ecc22b719ca0080b0a087dc213e809064fd70101700060abe46061644a07c708030d2442df88f088097fd4be6716442008712c42b3c41d18072a46859f3aab9473b81658300b48900b4bc4b100a248e097eec5c315a594200104b0a097d90f328e67b841590872583c438de9f104020524026fba0ae0ee1bd7d83601820cb1598030a4703ff42ab720a0847006058604fe802db1012b807e2a1f009c0cc107555318014652014fcd687815807f4b1e017561f47e840208a3822fa13101102e01f8a87c027033041d554c6005194804df1874401700fa3363e013064088fc5bfa900a22900a3e3d8035d10161601fe6fa960f50fc82010471c12fe0fa098063a08881e409014f37c0df06a1126380412092189182700060392097e5f))))
  h (by decide +kernel)
theorem jDt
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w<=r+2*i\/w+e<=r+g+i)
 (hp:HPass (2*g) u n ht)
 (hh3:g=0-> u%4=3-> -1<=ht)
 (tw4:(e-u)%4<=1):
 0<=8*k+5*r-3*e-4*w-4*g+24*i-7*b-16*v+a-(a%2)+2*(g-g%8)+6*ht:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨hl,h0,h1,hs,hn⟩:=hp
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f5:0 <= e:=by clear*-en;omega
  have f6:0 <= 1+(-e):=by clear*-eu;omega
  have f7:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f8:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f9:0 <= r:=by clear*-rn;omega
  have f10:0 <= i+k:=by clear*-ki;omega
  have f11:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f12:0 <= a:=by clear*-an;omega
  have f13:0 <= (-4)*(z/4)+z:=by clear*-zd;omega
  have f14:0 <= (4)*(z/4)+(-z):=by clear*-zd;omega
  have f15:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f16:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f17:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f18:0 <= 3+(4)*(u/4)+(-u):=wwP _
  have f19:0 <= 7+(8)*(g/8)+(-g):=zCc _
  have f20:(0 <= (2)*i+r+(-2)*w\/0 <= (-e)+g+i+r+(-w)):=by clear*-sp;omega
  have f21:0 <= g:=by clear*-g0;omega
  have f22:0 <= (-g):=by clear*-g0;omega
  have f23:(0 <= w\/0 <= k+w):=by clear*-zero;first | omega | (by_contra! tmp;have a0:=zero (by omega);omega)
  have f24:(0 <= (-v)\/0 <= (-2)+r):=by clear*-z3 ii vn iv;omega
  have f25:0 <= (-4)*((e-u)/4)+e+(-u):=zbG _ _
  have f26:0 <= 1+(4)*((e-u)/4)+(-e)+u:=by clear*-tw4;omega
  have f27:0 <= 2+ht:=by clear*-hl;omega
  have f28:(0 <= (-1)+(-4)*(u/4)+u\/0 <= ht):=by clear*-h0 g0;first | omega | (by_contra! tmp;have a0:=h0 (by omega) (by omega);omega)
  have f29:(0 <= 2+(4)*(u/4)+(-u)\/0 <= 1+ht):=by clear*-hh3 g0;first | omega | (by_contra! tmp;have a0:=hh3 (by omega) (by omega);omega)
  have f30:0 <= (-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w:=by clear*-bad g0;omega
  have f31:(0 <= (-1)+(-(g/8))\/0 <= (g/8)):=weD _
  have f32:(0 <= (-1)+(-((r-e)/2))\/0 <= ((r-e)/2)):=weD _
  have f33:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f34:(0 <= 2+(-r)\/0 <= (-3)+r):=wc0 2 (-3) _ rfl
  have f35:(0 <= (-1)+(g/8)+((r-e)/2)\/0 <= (-(g/8))+(-((r-e)/2))):=by clear*-;omega
  have f36:(0 <= (-1)+((r-e)/2)+(-2)*((e-u)/4)+(-2)*(z/4)+e+(-2)*i+(-2)*k+(2)*v\/0 <= (-((r-e)/2))+(2)*((e-u)/4)+(2)*(z/4)+(-e)+(2)*i+(2)*k+(-2)*v):=by clear*-;omega
  have f37:(0 <= (-2)+((e-u)/4)+(-3)*(u/4)+u\/0 <= 1+(-((e-u)/4))+(3)*(u/4)+(-u)):=by clear*-;omega
  have f38:(0 <= 1+(-k)\/0 <= (-2)+k):=wc0 1 (-2) _ rfl
  have f39:(0 <= (-1)+(g/8)+i+k+(-2)*v\/0 <= (-(g/8))+(-i)+(-k)+(2)*v):=by clear*-;omega
  have f40:(0 <= (-(g/8))+(-((e-u)/4))+(-(z/4))+(-i)+(-k)+v\/0 <= (-1)+(g/8)+((e-u)/4)+(z/4)+i+k+(-v)):=by clear*-;omega
  have f41:(0 <= (-1)+((e-u)/4)+(-3)*(z/4)+(-2)*i+(-r)+u+w\/0 <= (-((e-u)/4))+(3)*(z/4)+(2)*i+r+(-u)+(-w)):=by clear*-;omega
  have f42:(0 <= (-e)\/0 <= (-1)+e):=wdz _
  have f43:(0 <= (u/4)+(-(z/4))\/0 <= (-1)+(-(u/4))+(z/4)):=by clear*-;omega
  have f44:(0 <= (-v)\/0 <= (-1)+v):=wdz _
  have f45:(0 <= 1+(-(g/8))+(u/4)+(-(z/4))+(-g)+(-i)+(-k)+v\/0 <= (-2)+(g/8)+(-(u/4))+(z/4)+g+i+k+(-v)):=by clear*-;omega
  exact qZv (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/8))) (pZB 3 (pZL ((r-e)/2)) (pZL ((e-u)/4)))) (pZB 6 (pZB 5 (pZL (u/4)) (pZL (z/4))) (pZB 7 (pZL a) (pZB 8 (pZL b) (pZL e))))) (pZB 13 (pZB 11 (pZB 10 (pZL g) (pZL ht)) (pZB 12 (pZL i) (pZL k))) (pZB 15 (pZB 14 (pZL r) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,⟨f12,f13⟩⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,⟨f18,f19⟩⟩,⟨f20,⟨f21,f22⟩⟩⟩⟩⟩,⟨⟨⟨⟨f23,f24⟩,⟨f25,⟨f26,f27⟩⟩⟩,⟨⟨f28,⟨f29,f30⟩⟩,⟨f31,⟨f32,f33⟩⟩⟩⟩,⟨⟨⟨f34,⟨f35,f36⟩⟩,⟨f37,⟨f38,f39⟩⟩⟩,⟨⟨f40,⟨f41,f42⟩⟩,⟨f43,⟨f44,f45⟩⟩⟩⟩⟩⟩
 ·have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f5:0 <= e:=by clear*-en;omega
  have f6:0 <= 1+(-e):=by clear*-eu;omega
  have f7:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f8:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f9:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f10:0 <= a:=by clear*-an;omega
  have f11:0 <= z:=by clear*-zn;omega
  have f12:0 <= (-4)*(g/4)+g:=by clear*-gd;omega
  have f13:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f14:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f15:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f16:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f17:0 <= (-4)*(u/4)+u:=zaV _
  have f18:0 <= 3+(4)*(u/4)+(-u):=wwP _
  have f19:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f20:(0 <= i+r+(-w)\/(0 <= (-e)+(2)*g+(2)*i+r+(-2)*w\/0 <= 4+(-4)*e+(8)*g+(10)*i+(8)*r+(-10)*w)):=by clear*-ml;omega
  have f21:0 <= (-4)+g:=by clear*-ge gd;omega
  have f22:0 <= (-1)+(g/4):=by clear*-ge gd;omega
  have f23:0 <= (-z):=by clear*-zz;omega
  have f24:0 <= e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f25:0 <= (-g)+r:=by clear*-far;omega
  have f26:(0 <= (-2)*g+r+w\/0 <= (-2)*g+i+r):=by clear*-far;omega
  have f27:0 <= (-4)*((e-u)/4)+e+(-u):=zbG _ _
  have f28:0 <= 1+(4)*((e-u)/4)+(-e)+u:=by clear*-tw4;omega
  have f29:0 <= 2+ht:=by clear*-hl;omega
  have f30:(0 <= (-1)+(-4)*(u/4)+u\/0 <= 1+ht):=by clear*-h1;first | omega | (by_contra! tmp;have a0:=h1 (by omega);omega)
  have f31:(0 <= 3+(-g)\/(0 <= (-5)+g\/(0 <= (-u)\/(0 <= (4)*(u/4)+(-u)\/(0 <= (-2)+(-4)*(u/4)+u\/0 <= ht))))):=by clear*-hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f32:0 <= (-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w:=by clear*-bad ge;omega
  have f33:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f34:(0 <= 1+(-(g/4))\/0 <= (-2)+(g/4)):=wc0 1 (-2) _ rfl
  have f35:(0 <= 2+(-((r-e)/2))\/0 <= (-3)+((r-e)/2)):=wc0 2 (-3) _ rfl
  have f36:(0 <= (-((e-u)/4))\/0 <= (-1)+((e-u)/4)):=wdz _
  have f37:(0 <= (-e)\/0 <= (-1)+e):=wdz _
  have f38:(0 <= (-i)\/0 <= (-1)+i):=wdz _
  have f39:(0 <= 3+(-w)\/0 <= (-4)+w):=wc0 3 (-4) _ rfl
  have f40:(0 <= (-1)+(-(u/4))\/0 <= (u/4)):=weD _
  have f41:(0 <= ((e-u)/4)+(u/4)+(-e)\/0 <= (-1)+(-((e-u)/4))+(-(u/4))+e):=by clear*-;omega
  have f42:(0 <= 2+(-k)\/0 <= (-3)+k):=wc0 2 (-3) _ rfl
  have f43:(0 <= (-(u/4))\/0 <= (-1)+(u/4)):=wdz _
  have f44:(0 <= 6+(-w)\/0 <= (-7)+w):=wc0 6 (-7) _ rfl
  have f45:(0 <= 4+(-k)\/0 <= (-5)+k):=wc0 4 (-5) _ rfl
  have f46:(0 <= (-v)\/0 <= (-1)+v):=wdz _
  have f47:(0 <= (-((e-u)/4))+(3)*(u/4)+e+(-u)\/0 <= (-1)+((e-u)/4)+(-3)*(u/4)+(-e)+u):=by clear*-;omega
  have f48:(0 <= 1+(-((r-e)/2))\/0 <= (-2)+((r-e)/2)):=wc0 1 (-2) _ rfl
  have f49:(0 <= 4+(-w)\/0 <= (-5)+w):=wc0 4 (-5) _ rfl
  have f50:(0 <= (-2)+(3)*((e-u)/4)+(-(u/4))+u\/0 <= 1+(-3)*((e-u)/4)+(u/4)+(-u)):=by clear*-;omega
  have f51:(0 <= ((e-u)/4)\/0 <= (-1)+(-((e-u)/4))):=by clear*-;omega
  have f52:(0 <= 6+(-u)\/0 <= (-7)+u):=wc0 6 (-7) _ rfl
  have f53:(0 <= 6+(-((r-e)/2))+(2)*((e-u)/4)+(-(u/4))\/0 <= (-7)+((r-e)/2)+(-2)*((e-u)/4)+(u/4)):=by clear*-;omega
  have f54:(0 <= 5+(-k)\/0 <= (-6)+k):=wc0 5 (-6) _ rfl
  have f55:(0 <= 1+(-(u/4))\/0 <= (-2)+(u/4)):=wc0 1 (-2) _ rfl
  exact qXR (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/4))) (pZB 3 (pZL (g/8)) (pZL ((r-e)/2)))) (pZB 6 (pZB 5 (pZL ((e-u)/4)) (pZL (u/4))) (pZB 7 (pZL a) (pZB 8 (pZL b) (pZL e))))) (pZB 13 (pZB 11 (pZB 10 (pZL g) (pZL ht)) (pZB 12 (pZL i) (pZL k))) (pZB 15 (pZB 14 (pZL r) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩,⟨⟨⟨⟨f28,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩⟩,⟨⟨⟨f42,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩,⟨⟨f49,⟨f50,f51⟩⟩,⟨⟨f52,f53⟩,⟨f54,f55⟩⟩⟩⟩⟩⟩
 ·have hn:=hn (by omega) (by omega)
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-e):=by clear*-eu;omega
  have f5:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f6:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f7:0 <= r:=by clear*-rn;omega
  have f8:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f9:0 <= a:=by clear*-an;omega
  have f10:0 <= z:=by clear*-zn;omega
  have f11:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f12:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f13:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f14:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f15:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f16:0 <= (-4)+g:=by clear*-ge gd;omega
  have f17:0 <= (-1)+(g/4):=by clear*-ge gd;omega
  have f18:0 <= (-z):=by clear*-zz;omega
  have f19:0 <= u:=by clear*-near;omega
  have f20:0 <= (-u):=by clear*-near;omega
  have f21:0 <= (-1)+n:=by clear*-near;omega
  have f22:(0 <= (-a)+(-2)*g+n+r+w\/0 <= (-2)*g+i+(2)*n+r):=by clear*-near;omega
  have f23:0 <= 2+ht+(-n):=by clear*-hn;omega
  have f24:(0 <= 3+(-n)\/0 <= (-3)+ht):=by clear*-hn;omega
  have f25:0 <= (-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w:=by clear*-bad ge;omega
  have f26:(0 <= 3+(-r)\/0 <= (-4)+r):=wc0 3 (-4) _ rfl
  have f27:(0 <= 1+(-((r-e)/2))\/0 <= (-2)+((r-e)/2)):=wc0 1 (-2) _ rfl
  have f28:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f29:(0 <= 1+(-k)\/0 <= (-2)+k):=wc0 1 (-2) _ rfl
  have f30:(0 <= 4+(-g)\/0 <= (-5)+g):=wc0 4 (-5) _ rfl
  have f31:(0 <= (-e)\/0 <= (-1)+e):=wdz _
  have f32:(0 <= (-((r-e)/2))\/0 <= (-1)+((r-e)/2)):=wdz _
  have f33:(0 <= (-ht)\/0 <= (-1)+ht):=wdz _
  have f34:(0 <= (-1)+(-((r-e)/2))\/0 <= ((r-e)/2)):=weD _
  exact xdQ (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/4))) (pZB 3 (pZL (g/8)) (pZL ((r-e)/2)))) (pZB 6 (pZB 5 (pZL a) (pZL b)) (pZB 7 (pZL e) (pZL g)))) (pZB 12 (pZB 10 (pZB 9 (pZL ht) (pZL i)) (pZB 11 (pZL k) (pZL n))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,f27⟩,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩⟩⟩
 ·have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f5:0 <= 1+(-e):=by clear*-eu;omega
  have f6:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f7:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f8:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f9:0 <= a:=by clear*-an;omega
  have f10:0 <= z:=by clear*-zn;omega
  have f11:0 <= (-4)*(g/4)+g:=by clear*-gd;omega
  have f12:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f13:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f14:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f15:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f16:0 <= (-4)*(u/4)+u:=zaV _
  have f17:0 <= 3+(4)*(u/4)+(-u):=wwP _
  have f18:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f19:0 <= (-4)+g:=by clear*-ge gd;omega
  have f20:0 <= (-z):=by clear*-zz;omega
  have f21:0 <= e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f22:0 <= (-a)+(-2)*g+r+w:=by clear*-high;omega
  have f23:0 <= a+(2)*g+(-r)+(-w):=by clear*-high;omega
  have f24:0 <= i+(2)*r+(-4)*v+(-w):=by clear*-high;omega
  have f25:0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear*-high;omega
  have f26:(0 <= (-v)\/0 <= (-1)+a):=by clear*-high ii iv vn;omega
  have f27:0 <= (-4)*((e-u)/4)+e+(-u):=zbG _ _
  have f28:0 <= 1+(4)*((e-u)/4)+(-e)+u:=by clear*-tw4;omega
  have f29:0 <= 2+ht:=by clear*-hl;omega
  have f30:(0 <= (-1)+(-4)*(u/4)+u\/0 <= 1+ht):=by clear*-h1;first | omega | (by_contra! tmp;have a0:=h1 (by omega);omega)
  have f31:(0 <= 3+(-g)\/(0 <= (-5)+g\/(0 <= (-u)\/(0 <= (4)*(u/4)+(-u)\/(0 <= (-2)+(-4)*(u/4)+u\/0 <= ht))))):=by clear*-hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f32:0 <= (-1)+(-2)*(a/2)+(-16)*(g/8)+(7)*b+(3)*e+(4)*g+(-6)*ht+(-24)*i+(-8)*k+(-5)*r+(16)*v+(4)*w:=by clear*-bad ge;omega
  have f33:(0 <= 1+(-k)\/0 <= (-2)+k):=wc0 1 (-2) _ rfl
  have f34:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f35:(0 <= 1+(-(g/4))\/0 <= (-2)+(g/4)):=wc0 1 (-2) _ rfl
  have f36:(0 <= (-(g/8))\/0 <= (-1)+(g/8)):=wdz _
  have f37:(0 <= 14+(-u)\/0 <= (-15)+u):=wc0 14 (-15) _ rfl
  have f38:(0 <= 2+(-((r-e)/2))\/0 <= (-3)+((r-e)/2)):=wc0 2 (-3) _ rfl
  have f39:(0 <= (-4)+(-((e-u)/4))\/0 <= 3+((e-u)/4)):=wc0 (-4) 3 _ rfl
  have f40:(0 <= 11+(-w)\/0 <= (-12)+w):=wc0 11 (-12) _ rfl
  have f41:(0 <= 1+(-(g/4))+(g/8)\/0 <= (-2)+(g/4)+(-(g/8))):=by clear*-;omega
  have f42:(0 <= 9+(-r)\/0 <= (-10)+r):=wc0 9 (-10) _ rfl
  have f43:(0 <= 3+(-((r-e)/2))\/0 <= (-4)+((r-e)/2)):=wc0 3 (-4) _ rfl
  have f44:(0 <= 11+b+g+(-2)*i+(-r)+(-u)\/0 <= (-12)+(-b)+(-g)+(2)*i+r+u):=by clear*-;omega
  have f45:(0 <= 3+(-(u/4))\/0 <= (-4)+(u/4)):=wc0 3 (-4) _ rfl
  have f46:(0 <= ((e-u)/4)+(u/4)+(-e)\/0 <= (-1)+(-((e-u)/4))+(-(u/4))+e):=by clear*-;omega
  have f47:(0 <= 8+(-r)\/0 <= (-9)+r):=wc0 8 (-9) _ rfl
  have f48:(0 <= (-1)+(-(g/4))+(2)*(g/8)+e+(-2)*g+(-i)+k+(-2)*r+(2)*w\/0 <= (g/4)+(-2)*(g/8)+(-e)+(2)*g+i+(-k)+(2)*r+(-2)*w):=by clear*-;omega
  have f49:(0 <= 12+(-g)\/0 <= (-13)+g):=wc0 12 (-13) _ rfl
  have f50:(0 <= (-a)\/0 <= (-1)+a):=wdz _
  have f51:(0 <= (-e)\/0 <= (-1)+e):=wdz _
  have f52:(0 <= (-5)+(-((e-u)/4))\/0 <= 4+((e-u)/4)):=wc0 (-5) 4 _ rfl
  have f53:(0 <= 17+(-w)\/0 <= (-18)+w):=wc0 17 (-18) _ rfl
  have f54:(0 <= 4+(-((r-e)/2))\/0 <= (-5)+((r-e)/2)):=wc0 4 (-5) _ rfl
  have f55:(0 <= (-6)+(-((e-u)/4))\/0 <= 5+((e-u)/4)):=wc0 (-6) 5 _ rfl
  have f56:(0 <= (-i)\/0 <= (-1)+i):=wdz _
  have f57:(0 <= (-u)\/0 <= (-1)+u):=wdz _
  have f58:(0 <= 1+(-((r-e)/2))\/0 <= (-2)+((r-e)/2)):=wc0 1 (-2) _ rfl
  have f59:(0 <= (-1)+(-((e-u)/4))\/0 <= ((e-u)/4)):=weD _
  have f60:(0 <= (-1)+(-(u/4))\/0 <= (u/4)):=weD _
  have f61:(0 <= 2+(-r)\/0 <= (-3)+r):=wc0 2 (-3) _ rfl
  have f62:(0 <= 6+(-u)\/0 <= (-7)+u):=wc0 6 (-7) _ rfl
  have f63:(0 <= 1+(-a)\/0 <= (-2)+a):=wc0 1 (-2) _ rfl
  have f64:(0 <= (-2)+(-((e-u)/4))+(-(u/4))+e\/0 <= 1+((e-u)/4)+(u/4)+(-e)):=by clear*-;omega
  have f65:(0 <= 2+(-k)\/0 <= (-3)+k):=wc0 2 (-3) _ rfl
  have f66:(0 <= (-2)+(-((e-u)/4))\/0 <= 1+((e-u)/4)):=wc0 (-2) 1 _ rfl
  exact xd5 (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/4))) (pZB 3 (pZL (g/8)) (pZL ((r-e)/2)))) (pZB 6 (pZB 5 (pZL ((e-u)/4)) (pZL (u/4))) (pZB 7 (pZL a) (pZB 8 (pZL b) (pZL e))))) (pZB 13 (pZB 11 (pZB 10 (pZL g) (pZL ht)) (pZB 12 (pZL i) (pZL k))) (pZB 15 (pZB 14 (pZL r) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,f27⟩⟩,⟨⟨f28,f29⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f33,f34⟩,⟨f35,f36⟩⟩,⟨⟨f37,f38⟩,⟨f39,f40⟩⟩⟩,⟨⟨⟨f41,f42⟩,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,⟨f48,f49⟩⟩⟩⟩⟩,⟨⟨⟨⟨f50,f51⟩,⟨f52,f53⟩⟩,⟨⟨f54,f55⟩,⟨f56,f57⟩⟩⟩,⟨⟨⟨f58,f59⟩,⟨f60,f61⟩⟩,⟨⟨f62,f63⟩,⟨f64,⟨f65,f66⟩⟩⟩⟩⟩⟩⟩
private def qkK:=(pZB 22 (pZB 11 (pZB 5 (pZB 2 (pZB 1 zBs zEy) (pZB 3 qT0 (pZB 4 zzf (pZL (pZQ (pZA zZJ nPJ)))))) (pZB 8 (pZB 6 nP9 (pZB 7 (pZL qp7) (pZL (pZQ FfZ)))) (pZB 9 (pZL (pZQ FdW)) (pZB 10 nPy jjw)))) (pZB 16 (pZB 13 (pZB 12 (pZL (pZQ (pZA (pZA Ffd qz5) nPl))) nPv) (pZB 14 (pZL (pZQ (pZA qe5 nPY))) (pZB 15 (pZL (pZQ (pZA (pZC (-4) 6) nPn))) (pZL (pZQ (pZA (pZC (4) 6) nPr)))))) (pZB 19 (pZB 17 (pZL (pZQ (pZA (pZA (pZA (pZA nPG nPC) nPP) nPl) nPr))) (pZB 18 (pZL (pZQ (pZA (pZA (pZA (pZA nPB nPO) nPN) nPj) nPn))) xp9)) (pZB 20 xxg (pZB 21 nP6 (pZL (pZQ nPY))))))) (pZB 33 (pZB 27 (pZB 24 (pZB 23 (pZL (pZQ (pZA (pZA nPD nPC) nPl))) (pZL (pZO (pZQ nPJ) (pZQ quZ)))) (pZB 25 (pZL (pZQ (pZA (pZA qZp nPQ) nPP))) (pZB 26 jRD (pZL (pZQ (pZA (pZA (pZA zFH nPE) nPL) nPN)))))) (pZB 30 (pZB 28 (pZL (pZQ (pZA (pZV 2) nPD))) (pZB 29 (pZL (pZO (pZQ (pZA nPA nPG)) (pZO (pZQ (pZA nPA nPB)) (pZO zSi (pZO (pZQ quZ) (pZO qdV (pZO qFc (pZO (pZQ (pZA nPA nPl)) (pZO (pZQ (pZA nPA nPj)) (pZO (pZQ (pZA nPA nPK)) (pZO qpY qyt))))))))))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA Fd0 (pZC (6) 8)) zFl) nP2) (pZC (-21) 11)) (pZC (-6) 12)) qSx) (pZC (-2) 14)) (pZC (16) 16)) (pZC (5) 17)))))) (pZB 31 zPO (pZB 32 (pZL qzn) nPf)))) (pZB 39 (pZB 36 (pZB 34 (pZL (pZO (pZQ xbp) (pZQ nPL))) (pZB 35 (pZL jXd) ztM)) (pZB 37 zzk (pZB 38 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA qTp nPc) (pZC (3) 6)) nPI) nPE) zRw) nPG) zPr) nPN) zM2) (pZC (2) 17))) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPW nPh) (pZC (-3) 6)) nPH) nPQ) qwA) nPB) zGv) nPP) qz5) (pZC (-2) 17))))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPA (pZC (3) 3)) nP3) nPQ) qwA) nP4) nPC) qz5) nPl)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZC (-3) 3) zHo) nPE) zRw) qEG) nPO) zM2) nPj))))))) (pZB 42 (pZB 40 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPA nPx) nPh) nPe) nPD) nPB) qe6)) (pZQ (pZA (pZA (pZA (pZA (pZA nP7 nPc) nPi) nPK) nPG) (pZC (2) 16))))) (pZB 41 (pZL jRc) (pZL qZ4))) (pZB 43 zFM (pZB 44 zHV (pZL Fd1)))))))
private def bKE:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem qFw (c:Int.Internal.Linear.Context) (h:present c qkK):False:=
 sumFalse c qkK
  (bKE 0x1e3e8109754b84087e004220530e1618330008248d07df23811800816100d72082c7c021e082013e392158008238d07de22e953a83a0be46780414211e138600af3c8b3cc00611c784ef4aa56103cc2348ce0219ce33158b023800a1391089ec4c31ce10a4f28df085040074ce93b89b4e8880619c8856e80405f0be68ef86160507141d32324602bf8bb853201c872218be4702300102c201aeb92649a22c73822458c1664c93d04191e0018672214b8fd20826a291803f9765400309c6038fe033a104ab2b4d78238835001047180f3ce5e1d28cf00828413c0f09c300671651800c238f09dc7e904135148c01fcbb2a00184e301c78c9d0b3e08d440272803cb1dcc010251a0fbc8644482c7c020a482013e38b4008238d07de54c70e170f31620610020243020ee1c3870e1c387032050c3e000400d38600ce8c0010471c103c1c42400df0710000379052900f84080202c3024e321089e24224008091009bc1c41400df0710540379e090080c100202c3022e2460940bc74a216b0c9128b4010471c0fbc1c42200de3c540000b0605b92dcc4010ce01fe2e5c80309c5834ed09c12c6590da000807160abba560010241816fa8008c0040b0806bf900d46803024201ce3f)
  h (by decide +kernel)
private def qld:=(pZB 22 (pZB 11 (pZB 5 (pZB 2 qfw (pZB 3 zT2 (pZB 4 nPz jUh))) (pZB 8 (pZB 6 zEy (pZB 7 zq9 qos)) (pZB 9 qz4 (pZB 10 (pZL (pZQ jXL)) nP1)))) (pZB 16 (pZB 13 (pZB 12 qjB xt3) (pZB 14 qeI (pZB 15 jRX Fc3))) (pZB 19 (pZB 17 (pZL (pZQ (pZA (pZC (-2) 0) nPe))) (pZB 18 nP8 xxg)) (pZB 20 (pZL (pZO (pZQ xpp) (pZO (pZQ (pZA (pZA (pZA (pZA nPH zpb) nP2) nPB) qe6)) (pZQ (pZA (pZA (pZA jf4 (pZC (10) 10)) (pZC (8) 12)) (pZC (-10) 16)))))) (pZB 21 zB9 zLk))))) (pZB 33 (pZB 27 (pZB 24 (pZB 23 zMs qz7) (pZB 25 xte (pZB 26 (pZL (pZO (pZQ xpp) (pZQ (pZA qyD nPR)))) (pZL (pZO (pZQ xpp) (pZQ (pZA qtw nPJ))))))) (pZB 30 (pZB 28 (pZL (pZQ FaA)) (pZB 29 qKK jLe)) (pZB 31 (pZL (pZO zvy zNl)) (pZB 32 xi7 (pZL (pZO zz3 jR5)))))) (pZB 39 (pZB 36 (pZB 34 (pZL FdG) (pZB 35 (pZL FdJ) nPf)) (pZB 37 zEz (pZB 38 (pZL qt5) (pZL Fes)))) (pZB 42 (pZB 40 (pZL (pZO (pZQ (pZA nPU nPW)) (pZQ (pZA nPd nPa)))) (pZB 41 (pZL jOs) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPS (pZD 0)) nPp) nPx) nPH) nPQ) nP2) nPD) nPB) zUW)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA xni nPZ) nP7) nPI) nPE) zER) nPK) nPG) zyt)))))) (pZB 43 (pZL qOL) (pZB 44 zGX qoP))))))
private def bKF:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i (WS 12 2)) (WS 12 2) 6 1 2
private theorem qNX (c:Int.Internal.Linear.Context) (h:present c qld):False:=
 sumFalse c qld
  (WD 32 (WS 12 2 0x840828) (WD 32 (jI 1411 0x1c74) (WD 32 (bKF 0x8cd2432950a142850a14c4c9aed830bef8b13e27b00fc33e75919960030ce3c267cdc104962cc26c3f782f118b7b1b2e400611c784cf5b0025710c1f6383c0e015cb2a800a138e089f49298009736b499c9a706200204e341c7ed668298c4a43ce4845c62bc5500411c7842f4d3272617e2454c24a6291d827b004f849ccfa374e8c5800e53900b9f304b814644a87603c0b36a5229d0010072011bd325e3a6403188e821248b253e49e2e060278200474bde900829c8068ff8a6038520112c2f9e34380008fd689000a339009deab103840122a204ab869b81007f3bf212014071e143c841a051a22e9430f02cdae53000200e3c217ad00712814492987e1e0700ae596c00509c7048f4c9890db190494c522ceee0009f09399f513cf480394e3c2b7885620126245570003e09b3a9c6900519c7846f5a06605028868383c0e011df25a00a138e089f085000031e10a100063933180002c1816f5420504a01458826b8d6e0239805fe8500a028f09de40e046221bc0f011a00da6800c051c0f3d081c08a5c3781e023401b4f00180a3c1f79038114a86f03c04680369a003014703cf411904481402ae2d) (WD 32 (WS 12 2 0x84080c) (WD 35 (WS 13 3 0x4119044814) (bKF 0x205694d2050ad3f0b10c582013ef78167154aa11c4d3a800a23910a9ef2958fab0421885f67647492731e8008138f07de21c219103fa02038220e183404e1ce49c49690c5125001c872619bd7020824c2c284364047069600180e381f7d498993585f1e7a1a15e25c4857a005f0274646cd18d7000c348f0b1ff8c335da28fe7008e03f17aa2e670014471c123e6e187f25985b985e232de44b6cf200288e3c247aec007843f5100a64d1e0628056b5e004114884af4c4cec23a51f269296b0148008138e079f39be8102c921415358414f82a68900af45d0014672215be042040000c74c98be023a476c24a6291da0027c24e67d1b80453cf480394e4030789808e46b049891a801f04d9d185c6900519c784cf2c0470d40a21a01e073292a392a008138f089f420569f858862c1009f7bc0b38aa5508e269d400511c8854f81081000031c5cfa606e0c02b7803e264a9493a580204a44247df0802044282a9053e544804764d17c00519c784cf5ac90104595d7011e14d8058006038e07de6419608c0040b0a07bde41e42000c784ca554ac9a8588fa9080e2015fdc23152a26a7c00309c8846f690a142a50ac1a407f0152310980000201c5830f98997c17391f69213ce011c04f0fd170b96600308e382879bc23391f69211ce998909e23a46172cc00611c7850f84a0b6c010b2bae023c29b00c000c071c0fbdb1004eb4314b2cdf10c2023b64d759440288e40277c2142000c74d397e249209e66291da0027c24e67d1b804fa31600394e402d7a474ae111018a4b89c31802439a616f500501c804ef343e2441cab106d07c569b0a8008038e081e98be023a422ca413ccc523b4004f849ccfa37009f480394e40307c808e2348872644ac01e059b5291500401c7848f842800018f4ac1a407f0152310980000201c5830f4c7be2d89309fe890fe22418f24c27a4f21818ca78a3f56a3b1620024e7241dbfbc219307fa208e4413c987a796013af143a432c6400390e48317a65f890a9244e533096e001f10b4d8bb52a800c038f0a5e27084221c9962b0028666c35130010071e113c637d4909ce05864c25985f459ce644a200288e44287d16840f98047487cb15acc400409c603cf320cb046002058503de82a2101044055d5a43c1152809b9cde11d39d22bf244028ce3c257d4ac28201f8403251de168a88d000c071a0f3cc832c11800816140f7a0a8840411015784280a018e5f))))))
  h (by decide +kernel)
private def qjF:=(pZB 18 (pZB 9 (pZB 4 (pZB 2 qfw (pZB 3 zT2 zzf)) (pZB 6 (pZB 5 (pZL (pZQ (pZA qAT nPJ))) zq9) (pZB 7 (pZL (pZQ (pZA (pZA zwH nPH) nPC))) (pZB 8 (pZL (pZQ (pZA (pZA zux nPI) nPO))) nPy)))) (pZB 13 (pZB 11 (pZB 10 (pZL (pZQ (pZA (pZA xf7 qz5) nPl))) nP1) (pZB 12 (pZL (pZQ nPn)) qeI)) (pZB 15 (pZB 14 (pZL (pZQ (pZA (pZA (pZA (pZA nPK nPC) nPP) nPl) nPr))) (pZL (pZQ (pZA (pZA (pZA (pZA nPD nPO) nPN) nPj) nPn)))) (pZB 16 nP8 (pZB 17 (pZL (pZQ (pZA zPk zxA))) zB9))))) (pZB 27 (pZB 22 (pZB 20 (pZB 19 zLk (pZL (pZQ nPr))) (pZB 21 (pZL (pZQ (pZA nPI nPJ))) nPz)) (pZB 24 (pZB 23 (pZL zvy) (pZL (pZO (pZQ (pZA (pZA qyD nPC) nPj)) (pZQ (pZA (pZA (pZA zuU nPT) nP4) nPC))))) (pZB 25 (pZL (pZQ (pZA (pZA qAd nPI) nPL))) (pZB 26 (pZL (pZQ (pZA (pZA (pZA nPX qgV) nPH) nPG))) xi7)))) (pZB 32 (pZB 29 (pZB 28 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA zo4 (pZD 2)) (pZC (-16) 4)) (pZC (6) 7)) zCY) zpb) (pZC (-21) 10)) (pZC (-6) 11)) qSx) (pZC (-2) 14)) (pZC (16) 16)) (pZC (5) 17)))) ztM) (pZB 30 nPf (pZB 31 zQc qef))) (pZB 34 (pZB 33 zE5 (pZL FdK)) (pZB 35 zF6 (pZB 36 (pZL qZ4) (pZL (pZO (pZQ nPl) (pZQ (pZA nPA nPj))))))))))
private theorem qGW (c:Int.Internal.Linear.Context) (h:present c qjF):False:=
 sumFalse c qjF
  (WD 23 (WD 29 (jI 132227 0x748a) (WD 30 (jI 803731 0x30914040a090a0d39e2c27ad1d0a056f45c1c598) (jI 668304 0x5e528234b005ef98a19545674671bc))) (WD 31 (jI 132484 0xd80045) (WD 32 (WD 29 (jI 132227 0x748a) (jI 799378 0x7fa94105650546715e1f17ccb25402e86244)) (WD 29 (jI 132227 0x748a) (WD 28 (jI 668561 0x5e2b34382043458b3bd30a0c554abc338) (WD 33 (WD 34 (WD 35 (WD 36 (jI 668561 0xa87c51e15921400012546971a2555b38) (jI 525200 0xa207d191024ccdf520c49a726d30)) (jI 398219 0x1a54c8c121041541)) (jI 664209 0x2f6f2b4b6112dc017bec1665595319f6)) (jI 668559 0x2a391100048c5e50084580f9a3d8)))))))
  h (by decide +kernel)
private def qk8:=(pZB 28 (pZB 14 (pZB 7 (pZB 3 (pZB 1 nP6 (pZB 2 nPv zT2)) (pZB 5 (pZB 4 nPz jUh) qSS)) (pZB 10 (pZB 8 qos (pZB 9 qz4 (pZL (pZQ jXL)))) jzC)) (pZB 21 (pZB 17 (pZB 15 jRX (pZB 16 Fc3 nP8)) (pZB 19 (pZB 18 xxg zB9) (pZB 20 zLk zMs))) (pZB 24 (pZB 22 qz7 (pZB 23 (pZL (pZQ (pZA qyD nPR))) (pZL (pZQ (pZA qtw nPJ))))) (pZB 26 (pZB 25 (pZL (pZQ (pZA (pZA (pZA nPT nP4) zrZ) nPJ))) (pZL (pZQ (pZA jpN (pZC (-5) 16))))) (pZB 27 (pZL (pZO zvy zNl)) (pZL (pZQ FaA))))))) (pZB 42 (pZB 35 (pZB 31 (pZB 29 qKK (pZB 30 jLe xi7)) (pZB 33 (pZB 32 (pZL (pZO zz3 jR5)) (pZL (pZO zz3 (pZO qUv (pZO (pZQ nPH) (pZO (pZQ (pZA nPS nPI)) (pZO qUW (pZO (pZQ qRs) (pZO qFc (pZO qdV (pZQ (pZA nPd (pZV 2))))))))))))) (pZB 34 (pZL FdG) (pZL FdJ)))) (pZB 38 (pZB 36 nPf (pZB 37 zKQ zGX)) (pZB 40 (pZB 39 (pZL FdK) (pZL (pZO (pZQ (pZA nPq nPM)) (pZQ (pZA nPs nPL))))) (pZB 41 (pZL qAH) (pZL jOs))))) (pZB 49 (pZB 45 (pZB 43 FMA (pZB 44 (pZL xYR) qoP)) (pZB 47 (pZB 46 qeV zEz) (pZB 48 zE5 (pZL (pZO (pZQ (pZA (pZK 5) nPM)) (pZQ (pZA zBp nPL))))))) (pZB 53 (pZB 51 (pZB 50 (pZL Fes) (pZL qOL)) (pZB 52 (pZL Feu) (pZL (pZO (pZQ (pZA nPs nPc)) (pZQ (pZA nPq nPh)))))) (pZB 55 (pZB 54 zQc (pZL (pZO (pZQ (pZA (pZK 16) nPJ)) (pZQ (pZA (pZN (pZK 17)) nPR))))) (pZB 56 (pZL (pZO (pZQ (pZA (pZK 8) nPK)) (pZQ (pZA (pZN (pZK 9)) nPD)))) (pZL (pZO (pZQ (pZA nPZ nPW)) (pZQ (pZA qRF nPa))))))))))
private def bKG:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 14 3)].getD i (WS 12 2)) (WS 12 2) 6 1 2
private theorem qNL (c:Int.Internal.Linear.Context) (h:present c qk8):False:=
 sumFalse c qk8
  (WD 31 (WS 12 2 0x83e824) (WD 31 (jI 398471 0x15810e714093) (WD 32 (WS 12 2 0x840824) (WD 35 (WS 13 3 0x4119040814) (WD 36 (jI 398471 0x16c10e714093) (WD 37 (bKG 0x263e7cfa04ea540bcbc295284007a1402fbe6296559d59c8028ca40287c0b53df1e33c900600a1b2868d0e3449214e58ba40186726163e040b90b051d8141d4a238c01469100c3eb1105780960a8a9398030a4482ef810200a87cd678f2ac100208aaaa971a25a1d17400519c9054f840850018f081000031e102050063c14690c05075288e30051a44030f84080c018f006b900040b0806be0407d02c1dae0112440a1420218030245032fa83441deea344221243a3e231cf449702782074528a892dc93e7a4024a7261dbe04081405791505e0f55031040083214c5552e344be231f348038ce4c317da1bbbdd64801064292ae971a25153ce8b000a33910a1f72160a3b0283a944718028d220187d07857a2f6a062040040c414e8949c544be12a8f000721c9860f15e45417ba06208013d0088531554b8d12f88c7cd200e33930c5f081000031e102050063d0a9091d8141d4a2383010601469120d3eb12da0e09aa2a20498030a4482ef5e13178f550c48204429aaa871e002b237cd200a33930b1f051a430141d4a238c01469100c3df41f40000c7a9091d8141d4a2383010601469120d3eb583b5c02248814284043006048a065e40b042b103405fd584c5ee86241760090a6aaa5c0051288df348028ce4c2c7c2040600c78035c80020584035f0204081020507a202a880106402bf280462217cd200a338e091e2046603bc6b69210009295882010471a103e056201ed048057d404c004d17da8028ca38237c2040000c7840814018fa121a61048ac008091409be102030063c01ae400102c201af840848018f1ac28141d4a2383010601469120d3e0fa030063c022c400102c201af56531411a1ab0d317ba502748afc9100a338f095e57) (WD 31 (bKG 0x291f759a08a82060599de985162a956619c00519c8850f850a142b17b3681781f3bf740847410290861e85828200baf0509f000c34920c1fa87c08fa08910869e108fb64011af844c20028ce3c287e4afc47d2c03f1516052588c940a5988d37ec67700ae328801262910d5f73609887cb9f807e0003c0420a9a20440a91f200a4470138aa150092949070f1846fc37cdfc22a38063184e0b898188160b92e2da6e155000e54920ddf5f047aa94500862094111540a0a011137c621da4c2110cc0020a9241bbde3bf6a02140082a360820c40082f8202840031123c2a7a0bc858411015785521621dccfc6e90106454918a0cfb4f0848f750ecb6800e43900b9f9081c05f9a012d37b9a4a5ac05200204e38217a0c88544100157c435a3be601a1968404465224047cd1e1022fd1ac52e0020891e193c5602fce907243561a62f08a9ce53207f244028ce402a795e640bdaba03011053a1310a4e000a25f4adc028e800721c9864f2bd17b57401240220a74262149c00144be95b8051d000e43930c9f62f0f80bf41042510869e108fb64011af84500519c7850f41790b082202ae6fd9d408a70412680c14ee7884bd9d2ce1d4018672015be10a000063c2141f00c72e23000058302de2b) (bKG 0x7cf9f58bd9a0408102040814380579e50428e9e1097b6401148a7c228028ce3c277e8dca8e043c02200ecf4088647673100102720113f80f008e9fb801080340841389d21680040a48048f2c92878113040a8544e3006158a06dfa87c08fa0851d3c211f6c8022914f844ce0028ce3c287b6fc59f0219181d23a0079d8b3260120059bb166a2fc0b16648bc0576660c00b4149088fe01fe8219c22a78425ed90045229f08a00a338f09df081000031e102050063da3ebe02bc38445b3489788b34522d133800a238f09dfb3449f811e8e08e6129f08e18e2f4f78c400411c884cfd45ef1d102c8104890c4825e041166d1186d0da0018091e16bd06f85e01bc015841114a2088953f80523e02ba8038ca442e798a7d6013c8018008ac4e9c9123424400619c784cf84080c018fa05e07cefdd0209d041a42187a160a0802ebc142940030d248307ea1f023e8214422a78423ed90046be1133800a338f0a1fb7e2cf810c8c0ea1d4762cc980480166ec59a8bf02c59922f015d9983002d052420bc5f33f6800a70048c888d92e23421427e108030923c2a7bc77ed40422128d8208310020502f0405380062247854f41790b082202af91a15feda10a3289dbdad94b614c400409c7842fc18882e7f48428fc001fbdae9166600204e38217c262015f6842b1c49e633696bf9080409c8046f1458057ad224544a13bd30a2c552acc36800a33900a5e57fb6842a44ede24b652d85310010271e10bdf41f40000c7c562f68f4fec7089508208c519e2820348f23c09200a14910a5e38087e0cad0c78125592fc91e6aa4d5e1940146720153d05e42c20880ab97e47f0dd3959c38f920303a9fc3919ee931c97d00821c805efe02fccc04701b4dee69296b02008138e081f92f6817b6afc066aa42850a84119007d5292989c01fc4e400e42910c5ed20d20f8063ae3700feb2a82c6e050770a2a894afc946e6828e69a57400729c906afa42011fdba100161c3d4231730571b000c2724123f13483483e018f0163fcc41830be03de65a8858a20014291c11be142850a142207017e6804b4dee69296b0148008138e085f41580be9d208486ac0044c2f74d3926e0922018672015be10a0f8063aa0d15f809eab4a03aa50d4846f387b21b2792acc900829c7862f842800018e766fd7ef3a40c521a1cd172be10712ed3966df9220186726183cb88c000160c0b7a0c883e410015783e80c018e5d))))))))
  h (by decide +kernel)
theorem xxB
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (tl:-2<=tw)
 (tc:-((e-u)%4)<=tw)
 (tn:u=0-> 0<n-> 4*((e+n)/4)-e<=tw)
 (va:v=1-> a=1)
 (mm:Mid72 i k r e w g a M):
 0<=6*k+5*r-3*e-5*w-2*g+21*i-6*b-16*v+a-(a%2)+2*(g-g%8)+2*tw+M:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f5:0 <= e:=by clear*-en;omega
  have f6:0 <= 1+(-e):=by clear*-eu;omega
  have f7:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f8:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f9:0 <= r:=by clear*-rn;omega
  have f10:0 <= i+k:=by clear*-ki;omega
  have f11:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f12:0 <= a:=by clear*-an;omega
  have f13:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f14:0 <= (-4)*(z/4)+z:=by clear*-zd;omega
  have f15:0 <= (4)*(z/4)+(-z):=by clear*-zd;omega
  have f16:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f17:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f18:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f19:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f20:0 <= g:=by clear*-g0;omega
  have f21:0 <= (-g):=by clear*-g0;omega
  have f22:0 <= i+r+(-w):=by clear*-wi;omega
  have f23:(0 <= (-v)\/0 <= (-2)+r):=by clear*-z3 ii vn iv;omega
  have f24:0 <= 3+(4)*((e-u)/4)+(-e)+u:=wwp _ _
  have f25:0 <= 2+tw:=by clear*-tl;omega
  have f26:0 <= (-4)*((e-u)/4)+e+tw+(-u):=by clear*-tc;omega
  have f27:0 <= M+i:=by clear*-mr;omega
  have f28:(0 <= (-1)+(-k)\/(0 <= (-1)+k\/(0 <= (-r)\/(0 <= (-2)+r\/(0 <= (-1)+g\/(0 <= (-1)+(-g)\/(0 <= (-1)+(-w)\/(0 <= (-1)+w\/(0 <= (-1)+(-i)\/(0 <= (-1)+i\/0 <= (-2)+M)))))))))):=by clear*-mz;first | omega | (by_contra! tmp;have a0:=mz (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f29:0 <= (-1)+(-2)*(a/2)+(-M)+(-16)*(g/8)+(6)*b+(3)*e+(2)*g+(-21)*i+(-6)*k+(-5)*r+(-2)*tw+(16)*v+(5)*w:=by clear*-bad g0;omega
  have f30:(0 <= (-1)+(-(g/8))\/0 <= (g/8)):=weD _
  have f31:(0 <= (-1)+(-((r-e)/2))\/0 <= ((r-e)/2)):=weD _
  have f32:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f33:(0 <= (-1)+(-tw)\/0 <= tw):=weD _
  have f34:(0 <= (-k)\/0 <= (-1)+k):=wdz _
  have f35:(0 <= (-b)\/0 <= (-1)+b):=wdz _
  have f36:(0 <= (-i)\/0 <= (-1)+i):=wdz _
  have f37:(0 <= (-1)+((r-e)/2)+(-((e-u)/4))+(3)*(z/4)+b+e+(-4)*i+(-k)+(-2)*r+(-u)+(4)*v+(2)*w\/0 <= (-((r-e)/2))+((e-u)/4)+(-3)*(z/4)+(-b)+(-e)+(4)*i+k+(2)*r+u+(-4)*v+(-2)*w):=by clear*-;omega
  have f38:(0 <= (-1)+(3)*(g/8)+(-2)*b+(-e)+(4)*i+(2)*k+r+(-4)*v+(-w)\/0 <= (-3)*(g/8)+(2)*b+e+(-4)*i+(-2)*k+(-r)+(4)*v+w):=by clear*-;omega
  have f39:(0 <= (-1)+(2)*(g/8)+((e-u)/4)+(z/4)+i+k+(-2)*v\/0 <= (-2)*(g/8)+(-((e-u)/4))+(-(z/4))+(-i)+(-k)+(2)*v):=by clear*-;omega
  have f40:(0 <= 3+(-k)\/0 <= (-4)+k):=wc0 3 (-4) _ rfl
  have f41:(0 <= (-v)\/0 <= (-1)+v):=wdz _
  have f42:(0 <= (-((r-e)/2))\/0 <= (-1)+((r-e)/2)):=wdz _
  have f43:(0 <= (-e)\/0 <= (-1)+e):=wdz _
  have f44:(0 <= 1+(-w)\/0 <= (-2)+w):=wc0 1 (-2) _ rfl
  exact qFw (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/4))) (pZB 3 (pZL M) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL ((e-u)/4))) (pZB 7 (pZL (z/4)) (pZB 8 (pZL a) (pZL b))))) (pZB 14 (pZB 11 (pZB 10 (pZL e) (pZL g)) (pZB 12 (pZL i) (pZB 13 (pZL k) (pZL r)))) (pZB 16 (pZB 15 (pZL tw) (pZL u)) (pZB 17 (pZL v) (pZB 18 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,f12⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f18⟩⟩,⟨f19,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩,⟨⟨f27,⟨f28,f29⟩⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩,⟨⟨⟨f33,⟨f34,f35⟩⟩,⟨f36,⟨f37,f38⟩⟩⟩,⟨⟨f39,⟨f40,f41⟩⟩,⟨f42,⟨f43,f44⟩⟩⟩⟩⟩⟩
 ·have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f5:0 <= e:=by clear*-en;omega
  have f6:0 <= 1+(-e):=by clear*-eu;omega
  have f7:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f8:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f9:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f10:0 <= a:=by clear*-an;omega
  have f11:0 <= z:=by clear*-zn;omega
  have f12:0 <= (-4)*(g/4)+g:=by clear*-gd;omega
  have f13:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f14:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f15:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f16:0 <= (-2)*(a/2)+a:=zAL _
  have f17:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f18:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f19:(0 <= i+r+(-w)\/(0 <= (-e)+(2)*g+(2)*i+r+(-2)*w\/0 <= 4+(-4)*e+(8)*g+(10)*i+(8)*r+(-10)*w)):=by clear*-ml;omega
  have f20:0 <= (-4)+g:=by clear*-ge gd;omega
  have f21:0 <= (-1)+(g/4):=by clear*-ge gd;omega
  have f22:0 <= (-z):=by clear*-zz;omega
  have f23:0 <= e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f24:0 <= (-g)+r:=by clear*-far;omega
  have f25:(0 <= i+r+(-w)\/0 <= (-a)+(-2)*g+r+w):=by clear*-far;omega
  have f26:(0 <= i+r+(-w)\/0 <= a+(2)*g+(-r)+(-w)):=by clear*-far;omega
  have f27:0 <= 3+(4)*((e-u)/4)+(-e)+u:=wwp _ _
  have f28:0 <= 2+tw:=by clear*-tl;omega
  have f29:0 <= (-4)*((e-u)/4)+e+tw+(-u):=by clear*-tc;omega
  have f30:(0 <= (-v)\/0 <= 1+(-a)):=by clear*-va ii iv vn;first | omega | (by_contra! tmp;have a0:=va (by omega);omega)
  have f31:0 <= M+i:=by clear*-mr;omega
  have f32:(0 <= (-g)\/(0 <= 2+(-r)\/(0 <= (-e)\/(0 <= (-2)+e\/(0 <= (-2)+a\/((0 <= (-1)+i\/0 <= (-1)+(-i))\/0 <= (-2)+M)))))):=by clear*-mo;first | omega | (by_contra! tmp;have a0:=mo (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f33:(0 <= (-1)+(-e)\/(0 <= (-1)+e\/(0 <= (-1)+(-i)\/(0 <= (-1)+i\/(0 <= 1+(-a)\/(0 <= (-3)+a\/0 <= (-2)+M)))))):=by clear*-me;first | omega | (by_contra! tmp;have a0:=me (by omega) (by omega) (by omega);omega)
  have f34:0 <= (-1)+(-2)*(a/2)+(-M)+(-16)*(g/8)+(6)*b+(3)*e+(2)*g+(-21)*i+(-6)*k+(-5)*r+(-2)*tw+(16)*v+(5)*w:=by clear*-bad ge;omega
  have f35:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f36:(0 <= (-a)\/0 <= (-1)+a):=wdz _
  have f37:(0 <= 2+(-k)\/0 <= (-3)+k):=wc0 2 (-3) _ rfl
  have f38:(0 <= 3+(-k)\/0 <= (-4)+k):=wc0 3 (-4) _ rfl
  have f39:(0 <= 2+(-((r-e)/2))\/0 <= (-3)+((r-e)/2)):=wc0 2 (-3) _ rfl
  have f40:(0 <= (-2)+(-((e-u)/4))\/0 <= 1+((e-u)/4)):=wc0 (-2) 1 _ rfl
  have f41:(0 <= (-2)+(-(a/2))+(-(g/4))+(2)*(g/8)+(-e)+(-g)+(2)*i+k+r+(-2)*v\/0 <= 1+(a/2)+(g/4)+(-2)*(g/8)+e+g+(-2)*i+(-k)+(-r)+(2)*v):=by clear*-;omega
  have f42:(0 <= (-(a/2))\/0 <= (-1)+(a/2)):=wdz _
  have f43:(0 <= 1+(-((r-e)/2))\/0 <= (-2)+((r-e)/2)):=wc0 1 (-2) _ rfl
  have f44:(0 <= 1+(-(g/4))\/0 <= (-2)+(g/4)):=wc0 1 (-2) _ rfl
  exact qNX (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/4))) (pZB 3 (pZL M) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL ((e-u)/4))) (pZB 7 (pZL a) (pZB 8 (pZL b) (pZL e))))) (pZB 13 (pZB 11 (pZB 10 (pZL g) (pZL i)) (pZB 12 (pZL k) (pZL r))) (pZB 15 (pZB 14 (pZL tw) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,f12⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f18⟩⟩,⟨f19,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩,⟨⟨f27,⟨f28,f29⟩⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩,⟨⟨⟨f33,⟨f34,f35⟩⟩,⟨f36,⟨f37,f38⟩⟩⟩,⟨⟨f39,⟨f40,f41⟩⟩,⟨f42,⟨f43,f44⟩⟩⟩⟩⟩⟩
 ·have tn:=tn (by omega) (by omega)
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f5:0 <= 1+(-e):=by clear*-eu;omega
  have f6:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f7:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f8:0 <= r:=by clear*-rn;omega
  have f9:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f10:0 <= a:=by clear*-an;omega
  have f11:0 <= z:=by clear*-zn;omega
  have f12:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f13:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f14:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f15:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f16:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f17:0 <= (-4)+g:=by clear*-ge gd;omega
  have f18:0 <= (-1)+(g/4):=by clear*-ge gd;omega
  have f19:0 <= (-z):=by clear*-zz;omega
  have f20:0 <= e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f21:0 <= u:=by clear*-near;omega
  have f22:0 <= (-u):=by clear*-near;omega
  have f23:(0 <= (-a)+(-2)*g+n+r+w\/0 <= (-2)*g+i+(2)*n+r):=by clear*-near;omega
  have f24:0 <= (-4)*((e+n)/4)+e+tw:=by clear*-tn;omega
  have f25:0 <= 3+(4)*((e+n)/4)+(-e)+(-n):=by clear*-tn;omega
  have f26:0 <= M+i:=by clear*-mr;omega
  have f27:0 <= (-1)+(-2)*(a/2)+(-M)+(-16)*(g/8)+(6)*b+(3)*e+(2)*g+(-21)*i+(-6)*k+(-5)*r+(-2)*tw+(16)*v+(5)*w:=by clear*-bad ge;omega
  have f28:(0 <= (-e)\/0 <= (-1)+e):=wdz _
  have f29:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f30:(0 <= 1+(-((e+n)/4))\/0 <= (-2)+((e+n)/4)):=wc0 1 (-2) _ rfl
  have f31:(0 <= (-1)+(-((r-e)/2))\/0 <= ((r-e)/2)):=weD _
  have f32:(0 <= (-((e+n)/4))\/0 <= (-1)+((e+n)/4)):=wdz _
  have f33:(0 <= 1+(-k)\/0 <= (-2)+k):=wc0 1 (-2) _ rfl
  have f34:(0 <= (-b)\/0 <= (-1)+b):=wdz _
  have f35:(0 <= (-v)\/0 <= (-1)+v):=wdz _
  have f36:(0 <= (-w)\/0 <= (-1)+w):=wdz _
  exact qGW (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/4))) (pZB 3 (pZL M) (pZL ((e+n)/4)))) (pZB 6 (pZB 5 (pZL (g/8)) (pZL ((r-e)/2))) (pZB 7 (pZL a) (pZB 8 (pZL b) (pZL e))))) (pZB 14 (pZB 11 (pZB 10 (pZL g) (pZL i)) (pZB 12 (pZL k) (pZB 13 (pZL n) (pZL r)))) (pZB 16 (pZB 15 (pZL tw) (pZL u)) (pZB 17 (pZL v) (pZB 18 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,f33⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩⟩⟩
 ·have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f5:0 <= e:=by clear*-en;omega
  have f6:0 <= 1+(-e):=by clear*-eu;omega
  have f7:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f8:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f9:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f10:0 <= a:=by clear*-an;omega
  have f11:0 <= z:=by clear*-zn;omega
  have f12:0 <= (-4)*(g/4)+g:=by clear*-gd;omega
  have f13:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f14:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f15:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f16:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f17:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f18:0 <= (-4)+g:=by clear*-ge gd;omega
  have f19:0 <= (-1)+(g/4):=by clear*-ge gd;omega
  have f20:0 <= (-z):=by clear*-zz;omega
  have f21:0 <= e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f22:0 <= (-a)+(-2)*g+r+w:=by clear*-high;omega
  have f23:0 <= a+(2)*g+(-r)+(-w):=by clear*-high;omega
  have f24:0 <= i+(2)*r+(-4)*v+(-w):=by clear*-high;omega
  have f25:0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear*-high;omega
  have f26:(0 <= (-v)\/0 <= 1+(-a)):=by clear*-high ii iv vn;omega
  have f27:0 <= 3+(4)*((e-u)/4)+(-e)+u:=wwp _ _
  have f28:0 <= 2+tw:=by clear*-tl;omega
  have f29:0 <= (-4)*((e-u)/4)+e+tw+(-u):=by clear*-tc;omega
  have f30:0 <= M+i:=by clear*-mr;omega
  have f31:(0 <= (-g)\/(0 <= 2+(-r)\/(0 <= (-e)\/(0 <= (-2)+e\/(0 <= (-2)+a\/((0 <= (-1)+i\/0 <= (-1)+(-i))\/0 <= (-2)+M)))))):=by clear*-mo;first | omega | (by_contra! tmp;have a0:=mo (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f32:(0 <= (-g)\/(0 <= 2+(-r)\/(0 <= (-e)\/(0 <= (-2)+e\/(0 <= (-1)+a\/(0 <= (-1)+(-a)\/(0 <= (-1)+(-i)\/(0 <= (-1)+i\/0 <= (-3)+M)))))))):=by clear*-mt;first | omega | (by_contra! tmp;have a0:=mt (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f33:(0 <= (-1)+(-e)\/(0 <= (-1)+e\/(0 <= (-1)+(-i)\/(0 <= (-1)+i\/(0 <= 1+(-a)\/(0 <= (-3)+a\/0 <= (-2)+M)))))):=by clear*-me;first | omega | (by_contra! tmp;have a0:=me (by omega) (by omega) (by omega);omega)
  have f34:0 <= (-1)+(-2)*(a/2)+(-M)+(-16)*(g/8)+(6)*b+(3)*e+(2)*g+(-21)*i+(-6)*k+(-5)*r+(-2)*tw+(16)*v+(5)*w:=by clear*-bad ge;omega
  have f35:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f36:(0 <= 2+(-r)\/0 <= (-3)+r):=wc0 2 (-3) _ rfl
  have f37:(0 <= 1+(-((r-e)/2))\/0 <= (-2)+((r-e)/2)):=wc0 1 (-2) _ rfl
  have f38:(0 <= 1+(-k)\/0 <= (-2)+k):=wc0 1 (-2) _ rfl
  have f39:(0 <= 4+(-u)\/0 <= (-5)+u):=wc0 4 (-5) _ rfl
  have f40:(0 <= (-i)\/0 <= (-1)+i):=wdz _
  have f41:(0 <= (-2)+(-((e-u)/4))\/0 <= 1+((e-u)/4)):=wc0 (-2) 1 _ rfl
  have f42:(0 <= 1+(-a)\/0 <= (-2)+a):=wc0 1 (-2) _ rfl
  have f43:(0 <= 4+(-g)\/0 <= (-5)+g):=wc0 4 (-5) _ rfl
  have f44:(0 <= 1+(-(g/4))\/0 <= (-2)+(g/4)):=wc0 1 (-2) _ rfl
  have f45:(0 <= (-v)\/0 <= (-1)+v):=wdz _
  have f46:(0 <= (-a)\/0 <= (-1)+a):=wdz _
  have f47:(0 <= (-(g/8))\/0 <= (-1)+(g/8)):=wdz _
  have f48:(0 <= 5+(-u)\/0 <= (-6)+u):=wc0 5 (-6) _ rfl
  have f49:(0 <= 3+(-k)\/0 <= (-4)+k):=wc0 3 (-4) _ rfl
  have f50:(0 <= (-(a/2))\/0 <= (-1)+(a/2)):=wdz _
  have f51:(0 <= 2+(-(g/4))\/0 <= (-3)+(g/4)):=wc0 2 (-3) _ rfl
  have f52:(0 <= (-5)+(-((e-u)/4))\/0 <= 4+((e-u)/4)):=wc0 (-5) 4 _ rfl
  have f53:(0 <= 1+(-(g/8))\/0 <= (-2)+(g/8)):=wc0 1 (-2) _ rfl
  have f54:(0 <= 16+(-w)\/0 <= (-17)+w):=wc0 16 (-17) _ rfl
  have f55:(0 <= 8+(-k)\/0 <= (-9)+k):=wc0 8 (-9) _ rfl
  have f56:(0 <= (g/4)+(-((r-e)/2))\/0 <= (-1)+(-(g/4))+((r-e)/2)):=by clear*-;omega
  exact qNL (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL (g/4))) (pZB 3 (pZL M) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL ((e-u)/4))) (pZB 7 (pZL a) (pZB 8 (pZL b) (pZL e))))) (pZB 13 (pZB 11 (pZB 10 (pZL g) (pZL i)) (pZB 12 (pZL k) (pZL r))) (pZB 15 (pZB 14 (pZL tw) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩,⟨⟨⟨⟨f28,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩⟩,⟨⟨⟨f42,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩,⟨⟨⟨f49,f50⟩,⟨f51,f52⟩⟩,⟨⟨f53,f54⟩,⟨f55,f56⟩⟩⟩⟩⟩⟩
private def qDz:=(pZB 11 (pZB 5 (pZB 2 (pZB 1 zEy (pZL (pZQ (pZA nPc nPI)))) (pZB 3 (pZL (pZQ (pZA (pZA nPF nPH) nPK))) (pZB 4 (pZL zNl) (pZL (pZQ (pZA (pZA nP7 nPi) nPT)))))) (pZB 8 (pZB 6 (pZL (pZQ (pZA (pZA nPx nPe) nPY))) (pZB 7 nP6 (pZL (pZQ (pZA nPI nPE))))) (pZB 9 (pZL (pZQ (pZA (pZA (pZA (pZA nPc zCY) zpb) zRw) nPG))) (pZB 10 (pZL zKI) xqS)))) (pZB 16 (pZB 13 (pZB 12 VCt (pZL (pZQ (pZA (pZA (pZK 7) (pZC (8) 2)) nPV)))) (pZB 14 nPv (pZB 15 (pZL (pZQ nPV)) (pZL (pZQ (pZA (pZA nPI nPT) nPG)))))) (pZB 19 (pZB 17 (pZL (pZO (pZQ nPK) (pZQ (pZA nPS nPT)))) (pZB 18 (pZL (pZO (pZQ (pZA (pZA (pZA nPZ nPE) nPY) nPB)) (pZQ (pZA (pZA (pZA nPZ nPQ) nPT) nPG)))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA xs4 (pZC (-24) 2)) (pZC (6) 5)) (pZC (2) 6)) (pZC (6) 7)) (pZC (-19) 8)) (pZC (-8) 9)) (pZC (-6) 10)) (pZC (20) 11)) (pZC (4) 12)))))) (pZB 20 (pZL qpp) (pZB 21 nPf zPO)))))
private theorem qYm (c:Int.Internal.Linear.Context) (h:present c qDz):False:=
 sumFalse c qDz
  (WD 19 (jI 398467 0xf500c) (WD 16 (WD 17 (WD 20 (jI 132227 0x6029) (WD 21 (jI 132228 0xf0023) (jI 664205 0xc62f0185c2c2c02e94ab10))) (WD 21 (jI 132228 0xf0023) (WD 20 (jI 132227 0x6029) (jI 664203 0x18c5e0313a5806d794580)))) (jI 664204 0x5e04b4b91846009a30844)))
  h (by decide +kernel)
private def qAM:=(pZB 20 (pZB 10 (pZB 5 (pZB 2 qUy (pZB 3 qNh (pZB 4 nPy jOI))) (pZB 7 (pZB 6 nPv (pZL (pZQ jZM))) (pZB 8 qfa (pZB 9 nPz qUE)))) (pZB 15 (pZB 12 (pZB 11 (pZL (pZQ jMm)) (pZL (pZQ jTK))) (pZB 13 xqS (pZB 14 (pZL (pZQ (pZA (pZA nPZ zEc) nPB))) jZZ))) (pZB 17 (pZB 16 qUX zMP) (pZB 18 qVr (pZB 19 zQe (pZL zvy)))))) (pZB 30 (pZB 25 (pZB 22 (pZB 21 jPb qT0) (pZB 23 (pZL (pZO (pZQ (pZA (pZC (-5) 8) qwA)) (pZQ (pZA (pZA nP3 nPD) nPL)))) (pZB 24 (pZL (pZO (pZQ (pZA (pZA nPE nPD) nPM)) (pZQ (pZA (pZA (pZA nPh zHo) nPK) nPM)))) (pZL (pZQ (pZA (pZA (pZA (pZA FdF (pZC (-8) 10)) (pZC (-6) 11)) (pZC (20) 13)) (pZC (4) 14))))))) (pZB 27 (pZB 26 nPf (pZL (pZO (pZQ (pZA nPX nPM)) (pZQ (pZA nPm nPL))))) (pZB 28 (pZL qUT) (pZB 29 zFM zWq)))) (pZB 35 (pZB 32 (pZB 31 (pZL (pZO (pZQ (pZA nPU nPY)) (pZQ (pZA nPd nPT)))) zEz) (pZB 33 zHV (pZB 34 zF6 zAD))) (pZB 37 (pZB 36 (pZL qDZ) (pZL qOL)) (pZB 38 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPX nPk) nPZ) zFo) (pZC (6) 3)) nPW) nPi) nPb) nPH) zFl) nP2) nPD) (pZC (-4) 13)) nPM)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPm (pZD 0)) nPp) zGf) (pZC (-6) 3)) nPa) nPe) nPV) nPI) (pZC (-3) 9)) zER) nPK) (pZC (4) 13)) nPL)))) (pZB 39 zxr (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPF nPZ) (pZC (-3) 2)) (pZC (6) 3)) nPi) nPb) nP3) zFl) nPT) nPu) (pZC (-3) 13))) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPS nPp) (pZC (3) 2)) (pZC (-6) 3)) nPe) nPV) zHo) (pZC (-3) 9)) nPY) zSr) (pZC (3) 13)))))))))))
private theorem xc4 (c:Int.Internal.Linear.Context) (h:present c qAM):False:=
 sumFalse c qAM
  (WD 22 (jI 664205 0x1315dbc85e68f009e0fb194c) (WD 25 (jI 132227 0x64e7) (WD 26 (jI 533133 0x5980ad5d12e00fd4b484a4) (WD 27 (jI 787343 0x22140780c8a5777b3ca20b089615640000) (WD 28 (jI 132227 0x418e) (WD 29 (WD 30 (WD 31 (WD 32 (jI 263052 0x8c00e0846120b21) (jI 533388 0x6857009616a0bbca2c93)) (jI 533388 0x137009616a0bbca2c906a)) (WD 33 (WD 34 (WD 23 (jI 664461 0xc1b47cc00c509daef2d8b288) (WD 35 (jI 664462 0x860da3e818a6276b84b2d8b2c8) (WD 36 (WS 13 3 0x412108c81e) (jI 533387 0x6017c25859b9bbd7241148)))) (jI 533387 0x5c047c02585bbbd7241148)) (WD 37 (jI 263051 0x36e88027ad0848c30) (WD 23 (jI 533135 0x6007800fe63082af210914422) (WD 38 (jI 533135 0x10c02fcc62615790848a003c28) (WD 39 (jI 263305 0x35600541562540) (jI 664209 0x1623003d3017c6a61d8941e2445a9b98c))))))) (jI 533388 0x33c0258ca0be8b049148)))))))
  h (by decide +kernel)
private def qAB:=(pZB 16 (pZB 8 (pZB 4 xpQ (pZB 6 (pZB 5 (pZL (pZQ (pZA xh2 nPM))) (pZL (pZQ xAt))) xCr)) (pZB 12 (pZB 10 (pZB 9 (pZL (pZQ (pZA nPE nPT))) (pZL (pZQ xNk))) (pZB 11 qfa zzf)) (pZB 14 (pZB 13 qUE qVv) (pZB 15 qTw qUX)))) (pZB 24 (pZB 20 (pZB 18 (pZB 17 zMP qVr) (pZB 19 qfe (pZL (pZQ (pZA nPb nPM))))) (pZB 22 (pZB 21 nPy (pZL zSi)) (pZB 23 (pZL xsp) xDz))) (pZB 28 (pZB 26 (pZB 25 xut (pZL jTd)) (pZB 27 (pZL (pZQ (pZA (pZA (pZA (pZA FdF (pZC (-8) 10)) (pZC (-6) 12)) (pZC (20) 14)) zPw))) zE5)) (pZB 30 (pZB 29 nPf (pZL qAH)) (pZB 31 zHV (pZB 32 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA zJd nPV) nPI) nPK) nPL)) (pZQ (pZA (pZA (pZA (pZA nPa nPb) nPH) nPD) nPM)))) zF6))))))
private def bKH:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28)))].getD i (WS 12 2)) (WS 12 2) 6 1 1
private theorem xds (c:Int.Internal.Linear.Context) (h:present c qAB):False:=
 sumFalse c qAB
  (bKH 0x163060c183070d9e7c53d0defc0c05a42004d2800208a3c20f717c27a04bd7e00b80e0815009c24400c328f097dc228008120c0bf74c993e64c9c4030cb1070d522ee2cd2440008238d073ee66e6418d67e82f621802ea5b900208a4422f708a002048302fe0ca058067832824019c604c09000812140ef70216486091610014747804003400b8864018852013fb8450010241817f065044033bc64c9f3264e1610990062f40b648da970280200e341ef708a002048302fe0ca058067832824019c604c09000812140ef148022383062428115c102284854c10b00a339109fe0ca08806762890840a21721004038b057e0c2058067830824019db3879f14f437bf030169080134a0008228f083dc228008120c0bfe41d98c006048403be0c208806760c183060e1b3cf8a7a1bdf8180b484009a500041147841ec2f005a52bdd2634c8118001467180efb8450010241817ec99326504c45442d7550ec252c382c6c6402f081a60018052215fc1940b00cf065048033c084a139432eeee13583a307c56017467200061948855f065044033c1840b00cf061048033b670f3e29e86f7e0602d210026940010451e107b8450010241817fc83b31800c0908077c1841100ce4f)
  h (by decide +kernel)
private def qBh:=(pZB 25 (pZB 12 (pZB 6 (pZB 3 (pZB 1 zBs (pZB 2 zEy qT0)) (pZB 4 nPz (pZB 5 qy5 (pZL qp7)))) (pZB 9 (pZB 7 (pZL (pZQ FfZ)) (pZB 8 (pZL (pZQ FdW)) (pZL (pZQ (pZA (pZA Ffd zrZ) nPJ))))) (pZB 10 nPv (pZB 11 qjB (pZL (pZQ (pZA (pZC (-4) 2) nPT))))))) (pZB 18 (pZB 15 (pZB 13 Fe5 (pZB 14 qGT qPQ)) (pZB 16 xqS (pZB 17 (pZL (pZQ (pZA (pZA nPZ qha) nPL))) (pZL (pZQ (pZA (pZA nPF (pZC (2) 6)) nPM)))))) (pZB 21 (pZB 19 xp9 (pZB 20 xcV qVT)) (pZB 23 (pZB 22 zMP (pZL (pZQ xco))) (pZB 24 zMs (pZL (pZQ (pZA nPE nPN)))))))) (pZB 38 (pZB 31 (pZB 28 (pZB 26 (pZL (pZQ (pZA (pZA (pZA nPV zER) nPC) nPR))) (pZB 27 (pZL (pZQ (pZA (pZA (pZA nPb nP2) nPO) nPJ))) FnL)) (pZB 29 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA nPU zuU) (pZC (4) 10)) (pZC (5) 11)) (pZC (4) 13)) (pZC (-5) 16)))) (pZB 30 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA xs4 (pZC (-24) 3)) (pZC (6) 8)) (pZC (-6) 9)) (pZC (6) 10)) (pZC (-19) 11)) (pZC (-8) 12)) (pZC (-6) 13)) (pZC (20) 15)) zM2))) nPf))) (pZB 34 (pZB 32 (pZL jRh) (pZB 33 (pZL (pZO (pZQ (pZA nPF nPM)) (pZQ (pZA nPS nPL)))) zEz)) (pZB 36 (pZB 35 (pZL (pZO (pZQ (pZA nPX nPO)) (pZQ (pZA nPm nPC)))) zGX) (pZB 37 zxr zAD)))) (pZB 44 (pZB 41 (pZB 39 qeV (pZB 40 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPA zFo) nPK) nPO) nPP) nPR)) (pZQ (pZA (pZA (pZA (pZA zGf nPD) nPC) nPN) nPJ)))) zKQ)) (pZB 42 zzk (pZB 43 zHV (pZL (pZO (pZQ (pZA (pZA nPU nPO) nPP)) (pZQ (pZA (pZA nPd nPC) nPN))))))) (pZB 47 (pZB 45 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPU nPk) nPZ) zFo) (pZC (6) 3)) nPH) nPE) nPY) qwA) nP4) nPC) zrZ) nPJ)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPd (pZD 0)) nPp) zGf) (pZC (-6) 3)) nPI) nPQ) nPT) zRw) qEG) nPO) zPw) nPR)))) (pZB 46 zE5 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPA qgV) nPa) nPE) nPO) nPP)) (pZQ (pZA (pZA (pZA (pZA qAd nPW) nPQ) nPC) nPN)))))) (pZB 49 (pZB 48 (pZL (pZO (pZQ (pZA (pZA Fby nPC) nPN)) (pZQ (pZA (pZA VLC nPO) nPP)))) (pZL (pZO (pZQ (pZA (pZA (pZA Fby nPD) nPC) nPN)) (pZQ (pZA (pZA (pZA VLC nPK) nPO) nPP))))) (pZB 50 (pZL qSI) (pZL (pZO (pZQ (pZA (pZA nPA zux) nPi)) (pZQ (pZA zwH nPe))))))))))
private def bKI:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem xo3 (c:Int.Internal.Linear.Context) (h:present c qBh):False:=
 sumFalse c qBh
  (bKI 0x3c7d02144914234c4aaa70228503aafbca920e28d8e000a338f08de55ab97b062c8703e4983e03fb003497863fe31627d90e74c3140018672417ba0c8826411015ef104087e04fc06b5924200033482014471e11bd8b006b33180201100302c402ef60c01accc840430000c0b100bb9407ec0a508046c02e86aa0520030146840e82d2129054057d89c61b4500fc325a148eca138008138e07df54d411b65100010122013781a0450020584035e94a2ea3e600e8522f59d1a04d95124b100c338e091e974e3c4de11289183147260a5606276e4c45c80390e442d7823c4a0c4144c41004048a059e50a70bf6604388749dc2d262b1282c22194430316000729c8860f4260f85c5f110c02525c5463428d1c648080519c804ceb3a2c79166022ab070c9852601fa9c00100720133d2476959808aae9a567040a008038c071c80ba5d26393009418af18b1a7d23244028ce402678c404a21060040b0a07bc894792b026c22012600c29100abcc24d5810ac104006148704de750e1c5ab86019a0174d8132b14a0008038f085e954ac50a11de30001fdd34ace081401007180fb99ba9540a8a0020243824e3227e492a02459106600c09140cbac4b7015c2091080a79880309c6036e39b600b9a136600c090e0a3afc3bc9810d1d38877172984cae0e1b8238f874801c10880729c986ae8212101044057a2140780d8a1757d3ca20b28814312b2000000601c8056e28300d4298174d12507040940010071c103b6848010241816e41)
  h (by decide +kernel)
theorem juA
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (flat:g=4-> z=0-> u=0-> 2<=D/\(4<=n-> 6<=D)):
 0<=8*k+6*r-2*e-4*w-6*g+19*i-6*b-20*v+2*a-2*(a%2)+4*(1*D)+3*(g-g%8)+8*(if 0<g then e else 0):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= (-b)+i:=by clear*-bi;omega
  have f2:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f3:0 <= 1+(-e):=by clear*-eu;omega
  have f4:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f5:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f6:0 <= r:=by clear*-rn;omega
  have f7:0 <= i+k:=by clear*-ki;omega
  have f8:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f9:0 <= a:=by clear*-an;omega
  have f10:0 <= 1+D:=by clear*-lo;omega
  have f11:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f12:0 <= 7+(8)*(g/8)+(-g):=zCc _
  have f13:0 <= g:=by clear*-g0;omega
  have f14:0 <= (-g):=by clear*-g0;omega
  have f15:0 <= i+r+(-w):=by clear*-wi;omega
  have f16:(0 <= (-v)\/0 <= (-2)+r):=by clear*-z3 ii vn iv;omega
  have f17:(0 <= D+k+(-r)+w\/0 <= D+(-k)+r+(-w)):=by clear*-zl;omega
  have f18:0 <= (-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(2)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w:=by clear*-bad g0;omega
  have f19:(0 <= (-1)+(-(g/8))\/0 <= (g/8)):=weD _
  have f20:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f21:(0 <= (-1)+(-((r-e)/2))\/0 <= ((r-e)/2)):=weD _
  exact qYm (pZB 6 (pZB 3 (pZB 1 (pZL (a/2)) (pZB 2 (pZL D) (pZL (g/8)))) (pZB 4 (pZL ((r-e)/2)) (pZB 5 (pZL a) (pZL b)))) (pZB 9 (pZB 7 (pZL e) (pZB 8 (pZL g) (pZL i))) (pZB 11 (pZB 10 (pZL k) (pZL r)) (pZB 12 (pZL v) (pZL w))))) ⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,f12⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f18⟩⟩,⟨f19,⟨f20,f21⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f5:0 <= e:=by clear*-en;omega
  have f6:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f7:0 <= a:=by clear*-an;omega
  have f8:0 <= z:=by clear*-zn;omega
  have f9:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f10:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f11:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f12:0 <= 1+D:=by clear*-lo;omega
  have f13:0 <= D+(-2)*(u/2)+u:=by clear*-lo;omega
  have f14:0 <= 1+(2)*(u/2)+(-u):=wfD _
  have f15:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f16:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f17:0 <= (-4)+g:=by clear*-ge gd;omega
  have f18:0 <= (-1)+(g/4):=by clear*-ge gd;omega
  have f19:0 <= (-z):=by clear*-zz;omega
  have f20:0 <= e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f21:0 <= (-g)+r:=by clear*-far;omega
  have f22:(0 <= (-5)*g+(4)*r\/0 <= (-2)*g+r+w):=by clear*-far;omega
  have f23:(0 <= i+r+(-w)\/0 <= a+(2)*g+(-r)+(-w)):=by clear*-far;omega
  have f24:0 <= (-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(-6)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w:=by clear*-bad ge;omega
  have f25:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f26:(0 <= 3+(-w)\/0 <= (-4)+w):=wc0 3 (-4) _ rfl
  have f27:(0 <= 1+(-u)\/0 <= (-2)+u):=wc0 1 (-2) _ rfl
  have f28:(0 <= (-(u/2))\/0 <= (-1)+(u/2)):=wdz _
  have f29:(0 <= (-1)+(-D)\/0 <= D):=weD _
  have f30:(0 <= 2+(-k)\/0 <= (-3)+k):=wc0 2 (-3) _ rfl
  have f31:(0 <= (-b)\/0 <= (-1)+b):=wdz _
  have f32:(0 <= (-i)\/0 <= (-1)+i):=wdz _
  have f33:(0 <= (-e)\/0 <= (-1)+e):=wdz _
  have f34:(0 <= 1+(-(g/4))\/0 <= (-2)+(g/4)):=wc0 1 (-2) _ rfl
  have f35:(0 <= 1+(-a)\/0 <= (-2)+a):=wc0 1 (-2) _ rfl
  have f36:(0 <= (-(a/2))\/0 <= (-1)+(a/2)):=wdz _
  have f37:(0 <= 3+(a/2)+D+(-2)*(g/4)+(6)*(g/8)+(-(u/2))+(-b)+e+(-g)+(3)*i+(2)*k+r+(-4)*v+(-w)\/0 <= (-4)+(-(a/2))+(-D)+(2)*(g/4)+(-6)*(g/8)+(u/2)+b+(-e)+g+(-3)*i+(-2)*k+(-r)+(4)*v+w):=by clear*-;omega
  have f38:(0 <= (-a)\/0 <= (-1)+a):=wdz _
  have f39:(0 <= 1+D+(-3)*(g/4)+(6)*(g/8)+(-b)+e+(-2)*g+(3)*i+k+(2)*r+(-3)*v\/0 <= (-2)+(-D)+(3)*(g/4)+(-6)*(g/8)+b+(-e)+(2)*g+(-3)*i+(-k)+(-2)*r+(3)*v):=by clear*-;omega
  exact xc4 (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL (u/2)) (pZL a)) (pZB 7 (pZL b) (pZL e)))) (pZB 12 (pZB 10 (pZB 9 (pZL g) (pZL i)) (pZB 11 (pZL k) (pZL r))) (pZB 14 (pZB 13 (pZL u) (pZL v)) (pZB 15 (pZL w) (pZL z))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨f27,⟨f28,f29⟩⟩⟩⟩,⟨⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩,⟨⟨f35,f36⟩,⟨f37,⟨f38,f39⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f5:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f6:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f7:0 <= r:=by clear*-rn;omega
  have f8:0 <= i+k:=by clear*-ki;omega
  have f9:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f10:0 <= a:=by clear*-an;omega
  have f11:0 <= z:=by clear*-zn;omega
  have f12:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f13:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f14:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f15:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f16:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f17:0 <= (-4)+g:=by clear*-ge gd;omega
  have f18:0 <= (-z):=by clear*-zz;omega
  have f19:0 <= e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f20:0 <= u:=by clear*-near;omega
  have f21:0 <= (-u):=by clear*-near;omega
  have f22:(0 <= (-a)+(-2)*g+n+r+w\/0 <= (-2)*g+i+(2)*n+r):=by clear*-near;omega
  have f23:0 <= D+(-g)+i+r:=by clear*-near;omega
  have f24:(0 <= 3+(-g)\/(0 <= (-5)+g\/(0 <= (-1)+z\/(0 <= (-1)+(-z)\/(0 <= 3+(-n)\/0 <= (-6)+D))))):=by clear*-flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f25:(0 <= 3+(-g)\/(0 <= (-5)+g\/(0 <= (-1)+z\/(0 <= (-1)+(-z)\/0 <= (-2)+D)))):=by clear*-flat near;by_contra! tmp;obtain ⟨d2,d6⟩:=flat (by omega) (by omega) (by omega);first|omega|have:=d6 (by omega);omega
  have f26:0 <= (-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(-6)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w:=by clear*-bad ge;omega
  have f27:(0 <= (-(g/8))\/0 <= (-1)+(g/8)):=wdz _
  have f28:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f29:(0 <= (-k)\/0 <= (-1)+k):=wdz _
  have f30:(0 <= (-i)\/0 <= (-1)+i):=wdz _
  have f31:(0 <= (-1)+(-((r-e)/2))+(-e)+g+(-n)+v\/0 <= ((r-e)/2)+e+(-g)+n+(-v)):=by clear*-;omega
  have f32:(0 <= (-e)\/0 <= (-1)+e):=wdz _
  exact xds (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL a)) (pZB 7 (pZL b) (pZL e)))) (pZB 12 (pZB 10 (pZB 9 (pZL g) (pZL i)) (pZB 11 (pZL k) (pZL n))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,f27⟩⟩,⟨⟨f28,f29⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f5:0 <= 1+(-e):=by clear*-eu;omega
  have f6:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f7:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f8:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f9:0 <= a:=by clear*-an;omega
  have f10:0 <= z:=by clear*-zn;omega
  have f11:0 <= (-4)*(g/4)+g:=by clear*-gd;omega
  have f12:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f13:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f14:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f15:0 <= 1+D:=by clear*-lo;omega
  have f16:0 <= D+(-2)*(u/2)+u:=by clear*-lo;omega
  have f17:0 <= 1+(2)*(u/2)+(-u):=wfD _
  have f18:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f19:0 <= (-4)*(u/4)+u:=zaV _
  have f20:0 <= 3+(4)*(u/4)+(-u):=wwP _
  have f21:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f22:0 <= (-4)+g:=by clear*-ge gd;omega
  have f23:0 <= (-z):=by clear*-zz;omega
  have f24:0 <= e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f25:0 <= (-a)+(-2)*g+r+w:=by clear*-high;omega
  have f26:0 <= a+(2)*g+(-r)+(-w):=by clear*-high;omega
  have f27:0 <= i+(2)*r+(-4)*v+(-w):=by clear*-high;omega
  have f28:0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear*-high;omega
  have f29:0 <= (-1)+(-4)*(a/2)+(-4)*D+(-24)*(g/8)+(6)*b+(-6)*e+(6)*g+(-19)*i+(-8)*k+(-6)*r+(20)*v+(4)*w:=by clear*-bad ge;omega
  have f30:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f31:(0 <= 3+(-w)\/0 <= (-4)+w):=wc0 3 (-4) _ rfl
  have f32:(0 <= 1+(-u)\/0 <= (-2)+u):=wc0 1 (-2) _ rfl
  have f33:(0 <= (-(u/2))\/0 <= (-1)+(u/2)):=wdz _
  have f34:(0 <= 3+(-r)\/0 <= (-4)+r):=wc0 3 (-4) _ rfl
  have f35:(0 <= 1+(-((r-e)/2))\/0 <= (-2)+((r-e)/2)):=wc0 1 (-2) _ rfl
  have f36:(0 <= (-(u/4))\/0 <= (-1)+(u/4)):=wdz _
  have f37:(0 <= 1+(-(g/4))\/0 <= (-2)+(g/4)):=wc0 1 (-2) _ rfl
  have f38:(0 <= (-v)\/0 <= (-1)+v):=wdz _
  have f39:(0 <= (-1)+(-2)*(g/4)+(-i)+(-r)+v+w\/0 <= (2)*(g/4)+i+r+(-v)+(-w)):=by clear*-;omega
  have f40:(0 <= 2+(-k)\/0 <= (-3)+k):=wc0 2 (-3) _ rfl
  have f41:(0 <= (-i)\/0 <= (-1)+i):=wdz _
  have f42:(0 <= (-e)\/0 <= (-1)+e):=wdz _
  have f43:(0 <= 2+(-r)+v\/0 <= (-3)+r+(-v)):=by clear*-;omega
  have f44:(0 <= 2+(a/2)+D+(-2)*(g/4)+(6)*(g/8)+(-b)+e+(-g)+(4)*i+(2)*k+r+(-4)*v+(-w)\/0 <= (-3)+(-(a/2))+(-D)+(2)*(g/4)+(-6)*(g/8)+b+(-e)+g+(-4)*i+(-2)*k+(-r)+(4)*v+w):=by clear*-;omega
  have f45:(0 <= (-(g/8))\/0 <= (-1)+(g/8)):=wdz _
  have f46:(0 <= (-1)+(4)*(g/8)+((r-e)/2)+e+(-r)+v\/0 <= (-4)*(g/8)+(-((r-e)/2))+(-e)+r+(-v)):=by clear*-;omega
  have f47:(0 <= (-1)+(4)*(g/8)+e+(-g)+r+(-v)\/0 <= (-4)*(g/8)+(-e)+g+(-r)+v):=by clear*-;omega
  have f48:(0 <= (-1)+(4)*(g/8)+e+(-g)+i+r+(-v)\/0 <= (-4)*(g/8)+(-e)+g+(-i)+(-r)+v):=by clear*-;omega
  have f49:(0 <= 3+(-(u/4))\/0 <= (-4)+(u/4)):=wc0 3 (-4) _ rfl
  have f50:(0 <= (-1)+(2)*(u/4)+(-(u/2))\/0 <= (-2)*(u/4)+(u/2)):=by clear*-;omega
  exact xo3 (pZB 9 (pZB 4 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZL (g/8)))) (pZB 6 (pZB 5 (pZL ((r-e)/2)) (pZL (u/4))) (pZB 7 (pZL (u/2)) (pZB 8 (pZL a) (pZL b))))) (pZB 13 (pZB 11 (pZB 10 (pZL e) (pZL g)) (pZB 12 (pZL i) (pZL k))) (pZB 15 (pZB 14 (pZL r) (pZL u)) (pZB 16 (pZL v) (pZB 17 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25,⟨f26,f27⟩⟩,⟨f28,⟨f29,f30⟩⟩⟩,⟨⟨f31,⟨f32,f33⟩⟩,⟨⟨f34,f35⟩,⟨f36,f37⟩⟩⟩⟩,⟨⟨⟨f38,⟨f39,f40⟩⟩,⟨f41,⟨f42,f43⟩⟩⟩,⟨⟨f44,⟨f45,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,f50⟩⟩⟩⟩⟩⟩
private def qEk:=(pZB 18 (pZB 9 (pZB 4 (pZB 2 qfw (pZB 3 zzz jk0)) (pZB 6 (pZB 5 zq9 xsU) (pZB 7 xqh (pZB 8 zNg xs7)))) (pZB 13 (pZB 11 (pZB 10 qp8 nP1) (pZB 12 zzf qeI)) (pZB 15 (pZB 14 qpQ qp2) (pZB 16 xmU (pZB 17 (pZL (pZQ (pZA (pZA nPk zwH) nPC))) qS0))))) (pZB 27 (pZB 22 (pZB 20 (pZB 19 zJR (pZL (pZO (pZQ (pZA (pZA xgh nPD) zyt)) (pZQ (pZA (pZA nPu nPG) zyt))))) (pZB 21 (pZL (pZO (pZQ (pZA (pZA nP2 nPB) zUW)) (pZQ (pZA (pZA VZU nPB) nPN)))) nP9)) (pZB 24 (pZB 23 (pZL zz3) (pZL (pZO (pZQ nPM) (pZQ (pZA nPS nPB))))) (pZB 25 (pZL (pZQ (pZA (pZA (pZC (-4) 4) nPI) nPO))) (pZB 26 (pZL (pZQ (pZA jom nPC))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA xoB (pZC (-3) 7)) (pZC (82) 8)) (pZC (41) 9)) (pZC (-100) 10)) (pZC (-41) 11)) (pZC (-41) 12)) (pZC (100) 14)) (pZC (11) 15)) (pZC (-85) 16)))))))) (pZB 31 (pZB 29 (pZB 28 zPO (pZL jqy)) (pZB 30 qef zKQ)) (pZB 33 (pZB 32 (pZL qpp) zFM) (pZB 34 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPg nPh) nPH) nPT) nPB) nPM) nPN)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA qQe nPc) nPI) nPY) nPG) nPL) nPP)))) (pZB 35 ztM (pZL (pZO (pZQ (pZA qUY nPH)) (pZQ (pZA qfC nPI))))))))))
private def bKJ:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun _=>((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 6 1 1
private theorem xbD (c:Int.Internal.Linear.Context) (h:present c qEk):False:=
 sumFalse c qEk
  (bKJ 0x36509a00847a084844f4211b05cbd090880a081e59a1fe8b62f0075c00b39c7870eea12e7013a825003e64a661006128b065f2c1029c0000e180e77cba33851b1f424405a8e517524a1a88f50464b8380010038d0ade8ecf1518cc403a1681a0ab5518a386390831e00418e382d73d7778ca41160e0f5a9019e12275ce64f5a2dcf80eb8012638f0cdc664f2e91c00af145a0d0abaeb085e00300e34257f209a8c0060484039debeff70207aee888d85c3fd7d142205103d6600bdb2f01d70051ca4038774f974670a363e84880b51ca2ea4943511ea08c970700020071a15bd1d9e2a319880742d034156aa31470c721063c00831c705ae7aeef194822c1c1eb52033c244eb9cc9eb45b9f01d70024c71e19bbcd12ec0058c5c2cda82a12ba75820bc00701c684efe41351800c0908073be814787d01128d363b19464a32fb8d831020deb5b8500024c71e18bd1f0f8bd74081476d8ec27ac8a3228c9f71b0620436e14000a31c806cfe41351800c0908073ae7cea24670f3446f201a8345a82a12bd446320823001c071a13bd1d9e2a319880742d034156aa31470c721063c00831c705af01480c0040b0806b9ea8bc92a0251a1ea89067024bac99d5b2783ac00801c705cf013108e17a0212113e8846dfa1211281e59a1fe8b62f0075c00b39c706af4787d01128d363b19464a32fb8d831020deb5b8500024c71e18bfaf05e2e2d0107a8c683d2710bd009175899aad89e075800a41c786afe41351800c0908073b85b10169a54487a514062a4944a30ac0c8171010038d0add3407aec67204f50638135146390a24f50419fccca40638012338f0c9e13a1347348e0040040487049cc2f59b2ec2eb44a240054040288e301e774f8664f2e91c00af145a0d0abaeb085e00300e34257f209a8c0060484039debeff70207adb63a2236170ff5f450881440f59803ef011f0051ca4038774fa109a39a470020020243824e33279748e00578a2d06855d75842f0018071a12bf904d46003024201cef1f0f0a1804dc28ca1d4228127450d0bc00701c604afe41351800c0908073be80d5c0f0826007506316c2bcd40ea15fc2f1c66bca042024e71e1938a3cf2f5c00a34c729713d51451453ece242806c80820092148066fe41351800c0908073e6002200102c201ae51)
  h (by decide +kernel)
private def qzA:=(pZB 14 (pZB 7 (pZB 3 (pZB 1 nPv (pZB 2 (pZL zKI) zBs)) (pZB 5 (pZB 4 XfT (pZL (pZQ (pZA nPb nPI)))) (pZB 6 (pZL (pZQ VGS)) nPy))) (pZB 10 (pZB 8 FtY (pZB 9 (pZL (pZQ XnZ)) (pZL (pZQ VT8)))) (pZB 12 (pZB 11 xmU (pZL (pZQ (pZA (pZA nPk nP7) nPT)))) (pZB 13 (pZL (pZQ (pZA (pZA nPF nPx) nPY))) zJR)))) (pZB 21 (pZB 17 (pZB 15 (pZL (pZQ xqO)) (pZB 16 zLk FF2)) (pZB 19 (pZB 18 qNh (pZL (pZO (pZQ (pZA (pZA qha nPE) nPB)) (pZQ (pZA (pZA qha nPb) nPE))))) (pZB 20 (pZL FDz) Fw3))) (pZB 24 (pZB 22 zE5 (pZB 23 zxr (pZL (pZO (pZQ (pZA nPX nPY)) (pZQ xco))))) (pZB 26 (pZB 25 zzk (pZL (pZO (pZQ (pZA nPq nPH)) qUG))) (pZB 27 nPf zQc)))))
private theorem xmB (c:Int.Internal.Linear.Context) (h:present c qzA):False:=
 sumFalse c qzA
  (WD 18 (WD 20 (WD 21 (jI 1208975 0xfa42046d941389c1387c5995f1f3c42edc129308) (WD 22 (jI 1073807 0xb84a4231b16e2e120b94833c4975ccc00ff047c) (WD 23 (jI 934542 0x40e400b482e343a5160dd86200f370c4) (WD 24 (jI 1069710 0x2dc902cc231b6e242e9ea4975c33803cf247c) (WD 25 (WD 26 (WD 27 (jI 132227 0x4d4c) (jI 398220 0x20051ac4210461521)) (jI 1069710 0x3d6902cc231bb02e007c89475c33ab74f275c)) (jI 934541 0x4b7202a30874a308a928b7ba3d4)))))) (jI 1069709 0x2a604481f4e9b07a51c32514a4ba294)) (jI 934541 0xa2f1551d28c22a4a04a28ba17c))
  h (by decide +kernel)
private def qAn:=(pZB 14 (pZB 7 (pZB 3 (pZB 1 nPv (pZB 2 (pZL zKI) XfT)) (pZB 5 (pZB 4 (pZL (pZQ (pZA nPF nPc))) (pZL (pZQ (pZA (pZA nP7 nPc) nPE)))) (pZB 6 (pZL (pZQ (pZA (pZA nPx nPh) nPQ))) nP9))) (pZB 10 (pZB 8 (pZL (pZQ VGS)) (pZB 9 nPy FtY)) (pZB 12 (pZB 11 (pZL (pZQ XnZ)) (pZL (pZQ VT8))) (pZB 13 zJR (pZL (pZQ xqO)))))) (pZB 21 (pZB 17 (pZB 15 FF2 (pZB 16 nP6 (pZL (pZQ nPY)))) (pZB 19 (pZB 18 (pZL (pZQ (pZA (pZA (pZA nPk nPi) nPb) nPE))) (pZL FDz)) (pZB 20 zxr zPO))) (pZB 24 (pZB 22 zF6 (pZB 23 (pZL FZA) (pZL xpl))) (pZB 26 (pZB 25 (pZL (pZO (pZQ (pZA nPU nPQ)) (pZQ (pZA nPd nPE)))) zzk) (pZB 27 (pZL (pZO (pZQ (pZA nPA nPG)) (pZQ nPB))) (pZL (pZO (pZQ (pZA qQe nPD)) (pZQ (pZA nPg nPK)))))))))
private theorem xjo (c:Int.Internal.Linear.Context) (h:present c qAn):False:=
 sumFalse c qAn
  (WD 19 (jI 1069710 0x5d041eac82dc28b89128eb867240099e4a0) (WD 20 (jI 132228 0xe8023) (WD 21 (WD 22 (jI 1069710 0x922c8211b64702e244a3ae19c026b70f22ec) (WD 23 (WD 24 (WD 25 (jI 1069711 0x5b804c961fc107ab2251712251d70cf491e4a0) (WD 26 (jI 926607 0xcf68c80a2544378403c289415da895710668) (WD 27 (jI 262795 0x322011a0175415481) (jI 263301 0x11809244)))) (jI 934542 0xf05a08d3c0026ba9c69111a18805cdd)) (jI 922510 0x31121d004d130f308568118fe05c618))) (jI 1073807 0x384947e020f5522285c24451d7334915b9e1))))
  h (by decide +kernel)
private def qEn:=(pZB 37 (pZB 18 (pZB 9 (pZB 4 (pZB 2 qUy (pZB 3 qNh nPy)) (pZB 6 (pZB 5 jOI (pZL (pZQ qIf))) (pZB 7 (pZL (pZQ jZM)) (pZB 8 qfa nPz)))) (pZB 13 (pZB 11 (pZB 10 (pZL (pZQ (pZA (pZC (-4) 1) nPI))) (pZL (pZQ (pZA qe5 nPH)))) (pZB 12 (pZL (pZQ jMm)) (pZL (pZQ jTK)))) (pZB 15 (pZB 14 xmU (pZL (pZQ (pZA (pZA nPk zEc) nPB)))) (pZB 16 jZZ (pZB 17 (pZL (pZQ (pZA nPZ zFo))) zJR))))) (pZB 27 (pZB 22 (pZB 20 (pZB 19 zLk (pZL zvy)) (pZB 21 jPb (pZL (pZQ (pZA xHp nPL))))) (pZB 24 (pZB 23 (pZL (pZQ (pZA (pZA (pZA nPE nPu) (pZC (-4) 13)) nPM))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA nPU zVl) (pZC (4) 8)) (pZC (5) 9)) qwA) (pZC (-5) 14))))) (pZB 25 (pZL (pZQ (pZA (pZA qAd nPb) nPG))) (pZB 26 (pZL (pZQ (pZA (pZA (pZA nPF qgV) nPV) nPB))) (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA xoB (pZC (-3) 6)) (pZC (-15) 7)) (pZC (41) 8)) (pZC (-100) 9)) (pZC (-41) 10)) (pZC (-41) 11)) (pZC (100) 13)) (pZC (11) 14)) (pZC (-85) 15)))))))) (pZB 32 (pZB 29 (pZB 28 (pZL Fdt) zEz) (pZB 30 (pZL qt5) (pZB 31 (pZL (pZO (pZQ (pZA nPS nPo)) (pZQ (pZA nPF nPg)))) qoP))) (pZB 34 (pZB 33 jYt (pZL (pZO (pZQ (pZA nPd nPo)) (pZQ (pZA nPU nPg))))) (pZB 35 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPF (pZC (2) 1)) nPQ) nPK) nPC)) (pZQ (pZA (pZA (pZA (pZA nPS (pZC (-2) 1)) nPE) nPD) nPO)))) (pZB 36 (pZL (pZO (pZQ (pZA (pZK 8) nPH)) (pZQ (pZA (pZN (pZK 9)) nPI)))) (pZL Feu))))))) (pZB 55 (pZB 46 (pZB 41 (pZB 39 (pZB 38 (pZL (pZO (pZQ (pZA (pZK 17) nPG)) (pZQ (pZA (pZN (pZK 18)) nPB)))) (pZL (pZO (pZQ (pZA (pZK 6) nPY)) (pZQ (pZA zv8 nPT))))) (pZB 40 (pZL (pZO (pZQ (pZA (pZA (pZA qzu nPg) nPV) nPB)) (pZQ (pZA (pZA (pZA (pZK 12) nPo) nPb) nPG)))) (pZL (pZO (pZQ (pZA nPs nPo)) (pZQ (pZA nPq nPg)))))) (pZB 43 (pZB 42 (pZL (pZO (pZQ (pZA (pZK 7) nPW)) (pZQ (pZA (pZN (pZK 8)) nPa)))) zHV) (pZB 44 Fw3 (pZB 45 nPf (pZL (pZO (pZQ (pZA (pZA (pZA xqO nPI) nPQ) nPK)) (pZQ (pZA (pZA (pZA (pZA nPX nPi) nPH) nPE) nPD)))))))) (pZB 50 (pZB 48 (pZB 47 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZC (2) 0) nP3) zIb) nPT) nPu) (pZC (-3) 13)) zPw)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA zo4 zHo) (pZC (-4) 9)) nPY) zSr) (pZC (3) 13)) zrZ)))) (pZL (pZO (pZQ (pZA (pZK 12) nPH)) (pZQ (pZA qzu nPI))))) (pZB 49 zAD (pZL (pZO (pZQ (pZA (pZK 12) nPW)) (pZQ (pZA qzu nPa)))))) (pZB 52 (pZB 51 (pZL (pZO (pZQ (pZA (pZA (pZA nPk nPe) nPE) zyt)) (pZQ (pZA (pZA (pZA zVJ nPi) nPQ) zUW)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZC (2) 1) (pZV 2)) nPQ) nPY) nPC) nPP)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPA (pZC (-2) 1)) (pZD 2)) nPE) nPT) nPO) nPN))))) (pZB 53 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZC (2) 0) (pZC (3) 1)) zGf) (pZC (-3) 8)) zIb) nP2) nPD) zPr) zPw)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA zo4 (pZC (-3) 1)) zFo) zCY) (pZC (-4) 9)) zER) nPK) zGv) zrZ)))) (pZB 54 (pZL (pZO (pZQ (pZA (pZK 10) nPW)) (pZQ (pZA (pZN (pZK 11)) nPa)))) (pZL (pZO (pZQ (pZA (pZA (pZK 11) nPK) zGv)) (pZQ (pZA (pZA (pZN (pZK 12)) nPD) zPr))))))))) (pZB 64 (pZB 59 (pZB 57 (pZB 56 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZK 7) (pZC (-3) 1)) nPI) nPK) nPC)) (pZQ (pZA (pZA (pZA (pZA (pZN (pZK 8)) (pZC (3) 1)) nPH) nPD) nPO)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZK 5) (pZD 0)) (pZC (3) 3)) nPa) nPV)) (pZQ (pZA (pZA (pZA (pZA zBp nPk) (pZC (-3) 3)) nPW) nPb))))) (pZB 58 (pZL (pZO (pZQ (pZA (pZK 23) nPM)) (pZQ (pZA (pZN (pZK 24)) nPL)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA zv8 (pZD 0)) nPg) nPa) nPV)) (pZQ (pZA (pZA (pZA (pZA (pZK 6) nPk) nPo) nPW) nPb)))))) (pZB 61 (pZB 60 zF6 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA nPk nPZ) nPe) (pZC (2) 7)) (pZC (-5) 8)) zuU) nPK) nPO) (pZC (4) 14)) zPw)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA zVJ nPp) nPi) zVl) (pZC (5) 8)) zpb) nPD) nPC) zX7) zrZ))))) (pZB 62 (pZL (pZO (pZQ (pZA (pZA nPq nPp) nPP)) (pZQ (pZA (pZA nPs nPZ) nPN)))) (pZB 63 (pZL (pZO (pZQ (pZA (pZK 26) nPM)) (pZQ (pZA (pZN (pZK 27)) nPL)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZK 20) nPI) nPK) nPC) nPM)) (pZQ (pZA (pZA (pZA (pZA (pZN (pZK 21)) nPH) nPD) nPO) nPL)))))))) (pZB 69 (pZB 66 (pZB 65 (pZL (pZO (pZQ (pZA (pZK 5) nPp)) (pZQ (pZA zBp nPZ)))) (pZL nPEP)) (pZB 67 (pZL (pZO (pZQ (pZA (pZK 15) nPW)) (pZQ (pZA (pZN (pZK 16)) nPa)))) (pZB 68 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZK 7) (pZD 0)) nPo) nPa) nPG)) (pZQ (pZA (pZA (pZA (pZA (pZN (pZK 8)) nPk) nPg) nPW) nPB)))) (pZL (pZO (pZQ (pZA (pZK 6) nPp)) (pZQ (pZA zv8 nPZ))))))) (pZB 71 (pZB 70 (pZL (pZO (pZQ (pZA (pZK 18) nPY)) (pZQ (pZA (pZN (pZK 19)) nPT)))) (pZL (pZO (pZQ (pZA (pZK 37) nPG)) (pZQ (pZA (pZN (pZK 38)) nPB))))) (pZB 72 (pZL (pZO (pZQ (pZA (pZK 18) nPW)) (pZQ (pZA (pZN (pZK 19)) nPa)))) (pZB 73 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA zVJ nPa) nPQ) nPY) zGv) nPN)) (pZQ (pZA (pZA (pZA (pZA (pZA nPk nPW) nPE) nPT) zPr) nPP)))) zFM)))))))
private def bKK:=tree85 WD (fun _=>((fun t=>jI (t%268435456) (t >>> 28)) 0)) (fun i=>[((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 14 3)].getD i ((fun t=>jI (t%268435456) (t >>> 28)))) ((fun t=>jI (t%268435456) (t >>> 28))) 7 1 2
private theorem xik (c:Int.Internal.Linear.Context) (h:present c qEn):False:=
 sumFalse c qEn
  (WD 27 (jI 1074062 0x3e001280386ae073a0e80548a0331dc2ca761) (WD 28 (WD 29 (jI 1340302 0xf7950000f185801c315c073506444540b069d4821) (WD 30 (WD 31 (jI 1340303 0x28387aec107a1141904bda2e7e83d094d241e24b22008f8) (WD 32 (WS 13 3 0x410107c822) (WD 33 (WD 34 (jI 263304 0x89800b443090) (bKK 0x8c9094b147e500aee62c413703bd07f8a3e350c137050527f25c41c70028871e1c1d4310c241401016100e3b02e3233342b3d136043826a04e0e90e6a3408d4c4e1425c1b800831c705c76a6c6e62787a7c7e80828486888a8c8e902c00406b86023c0c4c0ea1e55354019f613022a792e1c000e03900d4ec18f8e8209a220200809100b1d08e44620780a79502c40cf61810e0a4c0e91e6a3350063a9130228b848c00831c786a740f12318276320e020228161006058c07cf4dc2171bc1780a7242047821840283234d2f4253490799c44011f0028e7201e9c60828f1058090c010121c15399c14a0b3c42bc4043c04701c4c84a2390283630714402080082a4806e74209100822029e224821006e9019ca00dd944b3a4492712001ca518149d8259b009c2204a04010162417390b0f5c05fa203d2a008700944072a81505e82178a2a0831800a39c78707187602a015d1ec1bc057818e26294092391e00a8478718c84a45417b0016938f100eecf015d06117e68a027c8a556af168410c2f0412ec961ca5881e0750002d271e201dc1c9d1d9e1e8872e007eb1e86c0578132ae128970a82ce32154c05400414e40333b61004271b2af712fa0578400cecea163b85723f079c00939c6866735006ac49a7e05784d4b404fc5342acca329160368012038c0c4fd1386bcb8a16c0011f0c2a6e031c406600146720141c8219e26528c0101618123b7b2f5cc7b9bd3300870c944342a3d28f52e1099c5152815dc00a39c78727189e430b004830040587050e3c4b00df0001f8acc0764200c27160e9c450fc39f80cf6221bc7c547c20f49800310e34263e7242a83644043811c0e32cc6445139050ac61ca2010400929c806874809180af0351736213785e104800a038c088f208063b14b4010a4a00008071a0d1f1b18a016a0048c0101620153b11538813d801e3e148ef1fc82e88f3b2148cf66afe80719480607a0fe5b409f662e0d43bc42d6517a8350deb04c3900e338f0bcea0f73d7d0203d04280c81bd129b9bd01e834c1832125884023c002d091e1d9d3139414971625c0ae100cfc8290700184a28183af300b1f85c12812803382246a27721618027c29c0f3c468429118ca030800a41c887e7e01d660a006058403cf41508af7108210067044283221725ecfa10a283cce22011f0024e7201c1f898c2e0b806706c78280623e98904439d80a0669b97e40380e44343aa1e71572c405e0802730751e6a2a36a019d493044b0e5c80831480687569bc3804f04d409c1d23cd46811a989c284b8370010638e0b8eb4b840a333f0ee6078002384000c29180e1d2024ba7013c15c8ec510549e6040280e3022388887180eea96480420130d00301c683c7614109c832029ec3301d0860080b0a081c7c357013c04a00e21ce83a0152280cc770b29d840418e382f39024108c40a01773308d84b8bd420493f67a84851a7ae732719f0010010638f0c0e5f)) (jI 1180560 0x7d82789dc0211f246805e6611f1270f3846842a1794a0308)))) (bKK 0x15a4147039d37021c198009e0ec4781f1a2744018c06278284681bc0049ce403a3b063e3a08268880802024402c792543fc48c05faba588046a298cf3519a8031d489811030d7101063900d4ecc6e7ad9d8151001384188f0463a0270200cdc032840ac0020c9201a1d00b1e7ecc104f8a3402cd3bacc13e14e079e2342148bc65018400520e40393a880afc2f085353a8025100e037e2ac4a02a05e834408592da28888093a4807a7156077b0c07f58805260748f1a85466a00c7522604517091801063900e0e0d))) (jI 1209230 0x1a5014019aa09a0ec8f9a8e838d4e2684e249c772)))
  h (by decide +kernel)
theorem jji
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w<=r+2*i\/w+e<=r+g+i)
 (tw4:(e-u)%4<=1):
 0<=41*k+41*r-82*e-11*w-41*g+100*i+3*b-100*v+41*(1*D)+2*(g-g%8)+85*z+97*(if 0<g then e else 0):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= v:=by clear*-vn;omega
  have f3:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f4:0 <= 1+(-e):=by clear*-eu;omega
  have f5:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f6:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f7:0 <= r:=by clear*-rn;omega
  have f8:0 <= i+k:=by clear*-ki;omega
  have f9:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f10:0 <= a:=by clear*-an;omega
  have f11:0 <= z:=by clear*-zn;omega
  have f12:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f13:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f14:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f15:0 <= 1+D:=by clear*-lo;omega
  have f16:0 <= D+(-2)*(u/2)+u:=by clear*-lo;omega
  have f17:0 <= 1+(2)*(u/2)+(-u):=wfD _
  have f18:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f19:(0 <= (-a)+(-2)*g+k+(2)*w\/0 <= (2)*k+(-r)+(2)*w):=by clear*-sh;omega
  have f20:(0 <= (2)*i+r+(-2)*w\/0 <= (-e)+g+i+r+(-w)):=by clear*-sp;omega
  have f21:0 <= g:=by clear*-g0;omega
  have f22:0 <= (-g):=by clear*-g0;omega
  have f23:(0 <= (-v)\/0 <= (-2)+r):=by clear*-z3 ii vn iv;omega
  have f24:0 <= (-4)*((e-u)/4)+e+(-u):=zbG _ _
  have f25:0 <= 1+(4)*((e-u)/4)+(-e)+u:=by clear*-tw4;omega
  have f26:0 <= (-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(82)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z:=by clear*-bad g0;omega
  have f27:(0 <= (-1)+(-((r-e)/2))\/0 <= ((r-e)/2)):=weD _
  have f28:(0 <= 1+(-w)\/0 <= (-2)+w):=wc0 1 (-2) _ rfl
  have f29:(0 <= (-1)+(-(u/2))\/0 <= (u/2)):=weD _
  have f30:(0 <= 2+(-r)\/0 <= (-3)+r):=wc0 2 (-3) _ rfl
  have f31:(0 <= (-1)+(-(g/8))\/0 <= (g/8)):=weD _
  have f32:(0 <= (-((e-u)/4))\/0 <= (-1)+((e-u)/4)):=wdz _
  have f33:(0 <= ((r-e)/2)+(u/2)+(-e)+i+r+(-v)+(-w)\/0 <= (-1)+(-((r-e)/2))+(-(u/2))+e+(-i)+(-r)+v+w):=by clear*-;omega
  have f34:(0 <= (-e)\/0 <= (-1)+e):=wdz _
  have f35:(0 <= 1+(-((r-e)/2))+(-e)\/0 <= (-2)+((r-e)/2)+e):=by clear*-;omega
  exact xbD (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL D) (pZL (g/4))) (pZB 3 (pZL (g/8)) (pZL ((r-e)/2)))) (pZB 6 (pZB 5 (pZL ((e-u)/4)) (pZL (u/2))) (pZB 7 (pZL a) (pZL b)))) (pZB 12 (pZB 10 (pZB 9 (pZL e) (pZL g)) (pZB 11 (pZL i) (pZL k))) (pZB 14 (pZB 13 (pZL r) (pZL u)) (pZB 15 (pZL v) (pZB 16 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= v:=by clear*-vn;omega
  have f3:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f4:0 <= i+k:=by clear*-ki;omega
  have f5:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f6:0 <= z:=by clear*-zn;omega
  have f7:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f8:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f9:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f10:0 <= 1+D:=by clear*-lo;omega
  have f11:0 <= D+(-2)*(u/2)+u:=by clear*-lo;omega
  have f12:0 <= 1+(2)*(u/2)+(-u):=wfD _
  have f13:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f14:0 <= (-4)+g:=by clear*-ge gd;omega
  have f15:0 <= (-1)+(g/4):=by clear*-ge gd;omega
  have f16:0 <= e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f17:0 <= (-g)+r:=by clear*-far;omega
  have f18:(0 <= (-2)*g+r+w\/0 <= (-2)*g+i+r):=by clear*-far;omega
  have f19:0 <= (-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(-15)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z:=by clear*-bad ge;omega
  have f20:(0 <= (-z)\/0 <= (-1)+z):=wdz _
  have f21:(0 <= (-(u/2))\/0 <= (-1)+(u/2)):=wdz _
  have f22:(0 <= (-e)\/0 <= (-1)+e):=wdz _
  have f23:(0 <= 3+(-u)\/0 <= (-4)+u):=wc0 3 (-4) _ rfl
  have f24:(0 <= (-v)\/0 <= (-1)+v):=wdz _
  have f25:(0 <= 4+(-k)\/0 <= (-5)+k):=wc0 4 (-5) _ rfl
  have f26:(0 <= (-1)+(-D)\/0 <= D):=weD _
  have f27:(0 <= 1+(-(u/2))\/0 <= (-2)+(u/2)):=wc0 1 (-2) _ rfl
  exact xmB (pZB 7 (pZB 3 (pZB 1 (pZL D) (pZB 2 (pZL (g/4)) (pZL (g/8)))) (pZB 5 (pZB 4 (pZL (u/2)) (pZL b)) (pZB 6 (pZL e) (pZL g)))) (pZB 10 (pZB 8 (pZL i) (pZB 9 (pZL k) (pZL r))) (pZB 12 (pZB 11 (pZL u) (pZL v)) (pZB 13 (pZL w) (pZL z))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f3:0 <= 1+(-e):=by clear*-eu;omega
  have f4:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f5:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f6:0 <= r:=by clear*-rn;omega
  have f7:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f8:0 <= z:=by clear*-zn;omega
  have f9:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f10:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f11:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f12:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f13:0 <= (-4)+g:=by clear*-ge gd;omega
  have f14:0 <= e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f15:0 <= u:=by clear*-near;omega
  have f16:0 <= (-u):=by clear*-near;omega
  have f17:0 <= D+(-g)+i+r:=by clear*-near;omega
  have f18:0 <= (-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(-15)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z:=by clear*-bad ge;omega
  have f19:(0 <= (-e)\/0 <= (-1)+e):=wdz _
  have f20:(0 <= (-1)+(-((r-e)/2))\/0 <= ((r-e)/2)):=weD _
  have f21:(0 <= (-i)\/0 <= (-1)+i):=wdz _
  have f22:(0 <= 1+(-D)\/0 <= (-2)+D):=wc0 1 (-2) _ rfl
  have f23:(0 <= 2+(-k)\/0 <= (-3)+k):=wc0 2 (-3) _ rfl
  have f24:(0 <= 2+(-r)\/0 <= (-3)+r):=wc0 2 (-3) _ rfl
  have f25:(0 <= (-v)\/0 <= (-1)+v):=wdz _
  have f26:(0 <= (-1)+(-w)\/0 <= w):=weD _
  have f27:(0 <= (-1)+(-((r-e)/2))+v\/0 <= ((r-e)/2)+(-v)):=by clear*-;omega
  exact xjo (pZB 7 (pZB 3 (pZB 1 (pZL D) (pZB 2 (pZL (g/4)) (pZL (g/8)))) (pZB 5 (pZB 4 (pZL ((r-e)/2)) (pZL b)) (pZB 6 (pZL e) (pZL g)))) (pZB 10 (pZB 8 (pZL i) (pZB 9 (pZL k) (pZL r))) (pZB 12 (pZB 11 (pZL u) (pZL v)) (pZB 13 (pZL w) (pZL z))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f5:0 <= 1+(-e):=by clear*-eu;omega
  have f6:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f7:0 <= a:=by clear*-an;omega
  have f8:0 <= z:=by clear*-zn;omega
  have f9:0 <= (-4)*(g/4)+g:=by clear*-gd;omega
  have f10:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f11:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f12:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f13:0 <= 1+D:=by clear*-lo;omega
  have f14:0 <= D+(-2)*(u/2)+u:=by clear*-lo;omega
  have f15:0 <= 1+(2)*(u/2)+(-u):=wfD _
  have f16:0 <= (g/4)+(-2)*(g/8):=by clear*-gd;omega
  have f17:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f18:0 <= (-1)+(g/4):=by clear*-ge gd;omega
  have f19:0 <= (-z):=by clear*-zz;omega
  have f20:0 <= e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f21:0 <= (-a)+(-2)*g+r+w:=by clear*-high;omega
  have f22:0 <= i+(2)*r+(-4)*v+(-w):=by clear*-high;omega
  have f23:0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear*-high;omega
  have f24:0 <= (-4)*((e-u)/4)+e+(-u):=zbG _ _
  have f25:0 <= 1+(4)*((e-u)/4)+(-e)+u:=by clear*-tw4;omega
  have f26:0 <= (-1)+(-41)*D+(-16)*(g/8)+(-3)*b+(-15)*e+(41)*g+(-100)*i+(-41)*k+(-41)*r+(100)*v+(11)*w+(-85)*z:=by clear*-bad ge;omega
  have f27:(0 <= 1+(-k)\/0 <= (-2)+k):=wc0 1 (-2) _ rfl
  have f28:(0 <= (-b)\/0 <= (-1)+b):=wdz _
  have f29:(0 <= 2+(-r)\/0 <= (-3)+r):=wc0 2 (-3) _ rfl
  have f30:(0 <= (-2)+(-((e-u)/4))\/0 <= 1+((e-u)/4)):=wc0 (-2) 1 _ rfl
  have f31:(0 <= 1+(-(g/4))\/0 <= (-2)+(g/4)):=wc0 1 (-2) _ rfl
  have f32:(0 <= (-(g/8))\/0 <= (-1)+(g/8)):=wdz _
  have f33:(0 <= (-3)+(-((e-u)/4))\/0 <= 2+((e-u)/4)):=wc0 (-3) 2 _ rfl
  have f34:(0 <= 1+(2)*(g/4)+(-i)+(-r)+v\/0 <= (-2)+(-2)*(g/4)+i+r+(-v)):=by clear*-;omega
  have f35:(0 <= 8+(-g)\/0 <= (-9)+g):=wc0 8 (-9) _ rfl
  have f36:(0 <= 2+(-(g/4))\/0 <= (-3)+(g/4)):=wc0 2 (-3) _ rfl
  have f37:(0 <= 17+(-u)\/0 <= (-18)+u):=wc0 17 (-18) _ rfl
  have f38:(0 <= 6+(-k)\/0 <= (-7)+k):=wc0 6 (-7) _ rfl
  have f39:(0 <= (-13)+((e-u)/4)+(-e)+u\/0 <= 12+(-((e-u)/4))+e+(-u)):=by clear*-;omega
  have f40:(0 <= (-5)+(-((e-u)/4))\/0 <= 4+((e-u)/4)):=wc0 (-5) 4 _ rfl
  have f41:(0 <= 7+(-(u/2))\/0 <= (-8)+(u/2)):=wc0 7 (-8) _ rfl
  have f42:(0 <= (-i)\/0 <= (-1)+i):=wdz _
  have f43:(0 <= (-v)\/0 <= (-1)+v):=wdz _
  have f44:(0 <= (-1)+(-D)\/0 <= D):=weD _
  have f45:(0 <= (-4)+b+g+(-i)+(-r)\/0 <= 3+(-b)+(-g)+i+r):=by clear*-;omega
  have f46:(0 <= (2)*D+(-2)*g+(4)*i+k+(2)*r+(-3)*v+(4)*z\/0 <= (-1)+(-2)*D+(2)*g+(-4)*i+(-k)+(-2)*r+(3)*v+(-4)*z):=by clear*-;omega
  have f47:(0 <= 12+(-g)\/0 <= (-13)+g):=wc0 12 (-13) _ rfl
  have f48:(0 <= 1+(-(g/8))\/0 <= (-2)+(g/8)):=wc0 1 (-2) _ rfl
  have f49:(0 <= 12+(-(u/2))\/0 <= (-13)+(u/2)):=wc0 12 (-13) _ rfl
  have f50:(0 <= D+b+i+(2)*z\/0 <= (-1)+(-D)+(-b)+(-i)+(-2)*z):=by clear*-;omega
  have f51:(0 <= (2)*(g/4)+(g/8)+(-i)+(-k)+v+z\/0 <= (-1)+(-2)*(g/4)+(-(g/8))+i+k+(-v)+(-z)):=by clear*-;omega
  have f52:(0 <= (2)*D+(3)*(g/4)+(2)*(g/8)+(-3)*g+(4)*i+(2)*k+r+(-2)*v+(4)*z\/0 <= (-1)+(-2)*D+(-3)*(g/4)+(-2)*(g/8)+(3)*g+(-4)*i+(-2)*k+(-r)+(2)*v+(-4)*z):=by clear*-;omega
  have f53:(0 <= 10+(-(u/2))\/0 <= (-11)+(u/2)):=wc0 10 (-11) _ rfl
  have f54:(0 <= 11+(-r)+(2)*v\/0 <= (-12)+r+(-2)*v):=by clear*-;omega
  have f55:(0 <= 7+(-3)*(g/4)+g+(-r)+v\/0 <= (-8)+(3)*(g/4)+(-g)+r+(-v)):=by clear*-;omega
  have f56:(0 <= 5+(-D)+(3)*((e-u)/4)+(u/2)+(-e)\/0 <= (-6)+D+(-3)*((e-u)/4)+(-(u/2))+e):=by clear*-;omega
  have f57:(0 <= 23+(-w)\/0 <= (-24)+w):=wc0 23 (-24) _ rfl
  have f58:(0 <= (-7)+(-D)+((e-u)/4)+(u/2)+(-e)\/0 <= 6+D+(-((e-u)/4))+(-(u/2))+e):=by clear*-;omega
  have f59:(0 <= (-e)\/0 <= (-1)+e):=wdz _
  have f60:(0 <= D+(g/4)+b+(2)*e+(-5)*g+(-2)*i+(-r)+(-v)+(4)*w+(4)*z\/0 <= (-1)+(-D)+(-(g/4))+(-b)+(-2)*e+(5)*g+(2)*i+r+v+(-4)*w+(-4)*z):=by clear*-;omega
  have f61:(0 <= 4+(-(g/4))+z\/0 <= (-5)+(g/4)+(-z)):=by clear*-;omega
  have f62:(0 <= 26+(-w)\/0 <= (-27)+w):=wc0 26 (-27) _ rfl
  have f63:(0 <= 20+g+(-r)+v+(-w)\/0 <= (-21)+(-g)+r+(-v)+w):=by clear*-;omega
  have f64:(0 <= 5+(-(g/4))\/0 <= (-6)+(g/4)):=wc0 5 (-6) _ rfl
  have f65:(0 <= 2+(-(g/8))\/0 <= (-3)+(g/8)):=wc0 2 (-3) _ rfl
  have f66:(0 <= 15+(-(u/2))\/0 <= (-16)+(u/2)):=wc0 15 (-16) _ rfl
  have f67:(0 <= 7+(-D)+(-((e-u)/4))+(u/2)+(-u)\/0 <= (-8)+D+((e-u)/4)+(-(u/2))+u):=by clear*-;omega
  have f68:(0 <= 6+(-(g/4))\/0 <= (-7)+(g/4)):=wc0 6 (-7) _ rfl
  have f69:(0 <= 18+(-k)\/0 <= (-19)+k):=wc0 18 (-19) _ rfl
  have f70:(0 <= 37+(-u)\/0 <= (-38)+u):=wc0 37 (-38) _ rfl
  have f71:(0 <= 18+(-(u/2))\/0 <= (-19)+(u/2)):=wc0 18 (-19) _ rfl
  have f72:(0 <= (-1)+(-D)+(u/2)+(-i)+(-k)+(2)*v+(-z)\/0 <= D+(-(u/2))+i+k+(-2)*v+z):=by clear*-;omega
  have f73:(0 <= (-(u/2))\/0 <= (-1)+(u/2)):=wdz _
  exact xik (pZB 8 (pZB 4 (pZB 2 (pZB 1 (pZL D) (pZL (g/4))) (pZB 3 (pZL (g/8)) (pZL ((e-u)/4)))) (pZB 6 (pZB 5 (pZL (u/2)) (pZL a)) (pZB 7 (pZL b) (pZL e)))) (pZB 12 (pZB 10 (pZB 9 (pZL g) (pZL i)) (pZB 11 (pZL k) (pZL r))) (pZB 14 (pZB 13 (pZL u) (pZL v)) (pZB 15 (pZL w) (pZL z))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f13,f14⟩,⟨f15,⟨f16,f17⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18,f19⟩,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩⟩,⟨⟨⟨f27,f28⟩,⟨f29,⟨f30,f31⟩⟩⟩,⟨⟨f32,f33⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f37,f38⟩,⟨f39,f40⟩⟩,⟨⟨f41,f42⟩,⟨f43,⟨f44,f45⟩⟩⟩⟩,⟨⟨⟨f46,f47⟩,⟨f48,f49⟩⟩,⟨⟨f50,f51⟩,⟨f52,⟨f53,f54⟩⟩⟩⟩⟩,⟨⟨⟨⟨f55,f56⟩,⟨f57,f58⟩⟩,⟨⟨f59,f60⟩,⟨f61,⟨f62,f63⟩⟩⟩⟩,⟨⟨⟨f64,f65⟩,⟨f66,⟨f67,f68⟩⟩⟩,⟨⟨f69,f70⟩,⟨f71,⟨f72,f73⟩⟩⟩⟩⟩⟩⟩
private def qil:=(pZB 29 (pZB 14 (pZB 7 (pZB 3 (pZB 1 nPz (pZB 2 zBs (pZL (pZQ (pZA nPK nPP))))) (pZB 5 (pZB 4 (pZL (pZQ zoJ)) (pZL (pZQ (pZA (pZA nPF nPN) nPt)))) (pZB 6 zNg (pZL (pZQ qYU))))) (pZB 10 (pZB 8 (pZL (pZQ (pZA (pZA zwH nPG) nPj))) (pZB 9 (pZL (pZQ (pZA (pZA zux nPB) nPl))) qjB)) (pZB 12 (pZB 11 (pZL (pZQ (pZA nPP nPR))) (pZL (pZQ (pZA (pZA (pZA (pZA nPK (pZC (3) 15)) (pZC (2) 16)) (pZC (-4) 20)) nPw)))) (pZB 13 nP6 (pZL (pZQ (pZA zYI nPO))))))) (pZB 21 (pZB 17 (pZB 15 (pZL (pZQ (pZA (pZC (-4) 9) (pZV 22)))) (pZB 16 (pZL (pZQ (pZA zIb (pZD 22)))) (pZL (pZQ (pZA (pZA (pZA (pZA nPJ nPj) zou) nPw) (pZD 22)))))) (pZB 19 (pZB 18 (pZL (pZQ (pZA (pZA (pZA (pZA nPR nPl) nP0) nP5) (pZV 22)))) (pZL (pZQ (pZA (pZA nPZ nP3) zou)))) (pZB 20 (pZL (pZQ (pZA (pZA nPF zHo) nP0))) (pZL (pZQ (pZA zQ6 nPY)))))) (pZB 25 (pZB 23 (pZB 22 (pZL (pZQ (pZA qpS zou))) (pZL (pZQ (pZA (pZA nPX qz3) nP0)))) (pZB 24 xcD nPy)) (pZB 27 (pZB 26 (pZL zSi) (pZL (pZQ (pZA (pZA nPP nPj) nPw)))) (pZB 28 (pZL (pZO (pZQ nPt) (pZQ xvt))) (pZL (pZQ (pZA (pZA (pZA nPX (pZC (4) 6)) nPG) zou)))))))) (pZB 44 (pZB 36 (pZB 32 (pZB 30 (pZL (pZQ (pZA nPU nPn))) (pZB 31 (pZL (pZQ (pZA (pZA (pZA (pZC (-4) 6) nPB) nPn) nP0))) jRD)) (pZB 34 (pZB 33 (pZL (pZO (pZQ (pZA (pZA nPA qpS) zou)) (pZQ nPL))) (pZL (pZO (pZQ (pZA (pZA nPU qz3) nP0)) (pZQ (pZA nPF nPL))))) (pZB 35 (pZL (pZQ (pZA nPg nPP))) (pZL (pZO xrE (pZO qzv (pZO (pZQ nPl) (pZO (pZQ xvt) (pZO (pZQ (pZA nPA nPC)) (pZO (pZQ (pZA nPA nPO)) (pZO (pZQ (pZA nPA nPw)) (pZO (pZQ (pZA nPA nP5)) (pZO (pZQ (pZA nPA nPN)) (pZO (pZQ (pZA nPA nPP)) (pZQ qfC))))))))))))))) (pZB 40 (pZB 38 (pZB 37 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA xud (pZC (-64) 4)) (pZC (14) 11)) (pZC (7) 12)) (pZC (9) 13)) (pZC (-3) 14)) (pZC (-66) 15)) (pZC (-19) 16)) (pZC (-21) 17)) (pZC (-6) 18)) (pZC (52) 20)) (pZC (17) 21)))) nPf) (pZB 39 (pZL qzn) (pZL (pZO (pZQ nPr) (pZQ (pZA nPA nPn)))))) (pZB 42 (pZB 41 qef (pZL (pZO (pZQ (pZA nPF nPJ)) (pZQ (pZA nPS nPR))))) (pZB 43 (pZL (pZO (pZQ nPt) (pZQ (pZA nPA zoJ)))) (pZL (pZO (pZQ (pZA nPF nPw)) (pZQ (pZA nPS nP5)))))))) (pZB 51 (pZB 47 (pZB 45 zzk (pZB 46 qeV (pZL (pZO (pZQ (pZA nPS nPr)) (pZQ (pZA nPF nPn)))))) (pZB 49 (pZB 48 (pZL (pZO (pZQ nPw) (pZQ (pZA nPA nP5)))) (pZL Fd1)) (pZB 50 (pZL jXd) (pZL (pZO (pZQ (pZA nPe nPE)) (pZQ (pZA qRs nPQ))))))) (pZB 55 (pZB 53 (pZB 52 (pZL (pZO (pZQ (pZA nPU nPl)) (pZQ (pZA nPd nPj)))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA (pZA nPV nPE) nPD) zUW) nPl) nP5)) (pZQ (pZA (pZA (pZA (pZA (pZA (pZA nPA nPb) nPQ) nPK) zyt) nPj) nPw))))) (pZB 54 (pZL (pZO (pZQ (pZA nPA nPw)) (pZQ nP5))) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPb nPQ) nPN) nPJ) nPw)) (pZQ (pZA (pZA (pZA (pZA (pZA nPA nPV) nPE) nPP) nPR) nP5)))))) (pZB 57 (pZB 56 (pZL qZ4) zxr) (pZB 58 (pZL (pZO (pZQ (pZA (pZA nPS nPi) nPV)) (pZQ (pZA (pZA nPF nPe) nPb)))) (pZL (pZO (pZQ (pZA (pZA nPA (pZC (2) 7)) nPH)) (pZQ (pZA zVl nPI))))))))))
private def bKL:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 6 1 2
private theorem qIA (c:Int.Internal.Linear.Context) (h:present c qil):False:=
 sumFalse c qil
  (WD 37 (WS 13 3 0x4129050818) (WD 38 (jI 394372 0xfa01c8d) (WD 32 (WD 39 (WD 33 (WD 40 (jI 132484 0xf80046) (WD 35 (jI 799633 0x367f8e001c80486920234006361382a71b3) (WD 44 (bKL 0x2346b455883373fe3c0444946cb808e880b129c1d237801c8722173db52a9a3262adb808e4e7f1c0081c086991a00061c7530b749c2500186726183c9716a8f1fc38008110a81284f30a00004a494057673a39a00390e4c377dd600affc700205021a25c91a0002147d93aa12400619c985ef9c05ffe380104820013e48d00060c22f0b96245e800c33930c1ff2f1281330c44688000c29140c3f384abf8e004121a2c1082340000bf8cd9860030ce402b7b17f1c00824345086046800c666302a400619c804efd04380bf71bf8b8084430040c466e74a2010406084f4b04264240020a7281d3e36497017dfc38008110a81286708e21400009492d33b2d1e000e43930d5f1a3468d1a36cc5b86317809fc7f8e0001a0a59c15046800346b3022cd9a20030ce503479601893d360043821469dd80411c603af2c6bc315fc1c0000090480a24e160828000301813a1436000c44940d9fab0541c0424010000101620157a07220041808d86000202c482ef84685a01af08d000035f0589de4a7013e7f13808220042703a418d8a2008300c05fa102d1145400931ca07efdc631798007eccff0e0020440a59c50428000a8ab6268cf001887281abc5324b87c2040101618127b84120041808d86000202c482ef84683001af08d064035cff1e0206a04946c4dc7011d1016259a702c200390e402c7da2ac419b9ff1e02224a365c0474405894e0e91bc00e43910b9f91b41b42300d797017dfc38008110a81286708e21400009492d33b2d1e000e43930d5fa1b41b42300d721c50f2b31ff87c03070030c00b040060e7c48ea300ce9722caac05f00105494101fab631dd322c21b4414dc39a38041245838ff0d27980684c044d2180006148c06de81c88010602361800080b120bbeb52a999a80cffe3c0444946cb808e880b12cd1373033200390e402e7e89704774f04537f0e0010125041a31150000251258c1ad27b100e34930e1e7c00f135cc3111a400c29120bbcd8619c255fc7002090d25208d00002fe5ae0030ce402b7a138bf8e004121a4a411a00319996000619c804af6d8b212e2d3411e3f870010221502509e6140000949280aecefa400721c986ef13d2bfc700209040027c91a000c1845e172ce0800c33930b9e6a40727f8f0111251b15324744058971bbc9001c8720163ed3286c48dbfce004a048d39c361100b80002bc00f806194885efa436928e3fc7002090d1ce1082340000aec12df0018672216bee289b7c7f8e00128048f384208d00002bb04b7c00619c885afbd8052c6c10c7f1c0012804868b3911a00005fcb020038ce402e7e2c98018318044011e0080b100abcc4000a10d047180101224157e1646eff1c00250090d1ce14823400011f5c00619c8056f111b66cff1c00250090d1ce0d82340000af9b2800c33910b9e5f) (jI 934801 0x132cdcff8f0111251b2e023a202c4a70748dcd5a)))) (bKL 0xb0266ff8f0111053b2e023a202c4a4d5689b9ab401c872016be870d0bd9701bff8e004020454c8d00010a3e65cc04ea84900186728193f95f106d7c06fff1e02220a566b208e8808d8d918b412c062ca5d400721ca876ff8148050040584039f68ab1066e7fc78088829d97011d101625383a46f00390e442e7b6f120460020584035fba5ee1fe1c0020087439c108115000a60433630c0030d2442e7e499080110044850040588051fb23468d1a3468d1a346e8e6bc04f667f8e0000a2a8451200078f242ccb3e506000c33950d1f08d0b4035e11a00006b8a64970f84080202c3024f420e39b05045046004048a059f08d060035e11a0c806b9d021ff8e00148008e991a00321988f9406c00619c8056f40e34b8461408e0060488055f08d0dc035c9c28000160c0b78aed1e027a6cdfc5c042204028625373a510084c2636b88093614cac400829ca880ff800460020584035e29)) (bKL 0x1b161fe3c044494cd47011d1016259a26e6066400721c8058fa1b06601bc9988215fc570142289019cf0464622184280508c118550e624413160051ce5045790e03794c442fe2e02110c0107373a51008203046b83a9a214cb8400829ca07aff800460020584035e07)) (bKL 0x2c099bfe3c044454acb808e880b129355a26e6ad00721c805afa1c1ac05f85ff1e02222a565c04744058959a9c03775600390e44317da2ac419b9ff1e02222a565c0474405894e0e91bc00e43910b9edbc4811800816100d7ee97b87f8700080a150e704204540029810cd8c3000c34910b9f904013210022008500200101628197ece8e6bc04f667f8e0040a1a8451200078f242ccb3e505000c33950d1fd3991dafc04f679ff8f80c462b1b967c4008ec843170b8dfa8cf0de57e00414e54407a0e882a4130147f800460020584035e13))))
  h (by decide +kernel)
private def qja:=(pZB 25 (pZB 12 (pZB 6 (pZB 3 (pZB 1 zzz (pZB 2 nP6 VrD)) (pZB 4 (pZL (pZQ zou)) (pZB 5 Vus (pZL (pZQ zZJ))))) (pZB 9 (pZB 7 (pZL (pZQ Fk4)) (pZB 8 (pZL (pZQ Fts)) (pZL (pZQ FNd)))) (pZB 10 nP9 (pZB 11 (pZL (pZQ nP5)) (pZL jMX))))) (pZB 18 (pZB 15 (pZB 13 Flq (pZB 14 (pZL (pZQ FeR)) (pZL (pZQ Ftj)))) (pZB 16 jXY (pZB 17 (pZL (pZQ (pZA nP3 nPn))) Fak))) (pZB 21 (pZB 19 jZ6 (pZB 20 jUz jY4)) (pZB 23 (pZB 22 xcD (pZL (pZO (pZQ xjf) (pZO (pZQ (pZA (pZA (pZA (pZA nPK nP4) (pZC (2) 14)) nPR) (pZC (-2) 20))) (pZQ (pZA (pZA (pZA (pZA (pZA nPq zRw) (pZC (8) 12)) (pZC (10) 14)) (pZC (8) 16)) (pZC (-10) 20))))))) (pZB 24 (pZL (pZQ qTy)) zQe))))) (pZB 38 (pZB 31 (pZB 28 (pZB 26 (pZL (pZQ nPw)) (pZB 27 Fcy (pZL (pZQ (pZA nPG nPR))))) (pZB 29 (pZL (pZO (pZQ xjf) (pZQ (pZA jUS zoJ)))) (pZB 30 (pZL (pZO (pZQ xjf) (pZQ (pZA Fbs nPt)))) (pZL (pZQ jL8))))) (pZB 34 (pZB 32 jXP (pZB 33 jMW qKK)) (pZB 36 (pZB 35 jOb jXN) (pZB 37 jTc (pZL Fad))))) (pZB 44 (pZB 41 (pZB 39 (pZL (pZQ Fbr)) (pZB 40 nPf (pZL qDZ))) (pZB 42 (pZL jRG) (pZB 43 (pZL xpl) (pZL xfA)))) (pZB 47 (pZB 45 zAD (pZB 46 qdP (pZL (pZO (pZQ qIf) (pZQ (pZA nPS nPb)))))) (pZB 49 (pZB 48 zWq zF6) (pZB 50 (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPm (pZD 0)) qha) nPG) nPR)) (pZQ (pZA (pZA (pZA (pZA nPX nPk) (pZC (2) 6)) nPB) nPJ)))) ztM))))))
private def bKM:=tree85 WD (fun _=>(WS 13 3 0)) (fun i=>[(WS 13 3),((fun t=>jI (t%268435456) (t >>> 28))),(WS 12 2)].getD i (WS 13 3)) (WS 13 3) 6 1 2
private theorem qPh (c:Int.Internal.Linear.Context) (h:present c qja):False:=
 sumFalse c qja
  (WD 39 (WS 13 3 0x4139048812) (bKM 0x2852c88047bc5638010482a4062fafe8180c60ae55647500146728183e6027a6380104869aa18fe08fee8818505730c8ea0028ce50307ba952a54a952aa2c59633fd2604cdd8f719e2ddc0730c13fd4f02624cd7917b687cd91d760051ce483d7c631e6516981c00000631084518c560cc1237d11000121e57433473001063950f5f5af2497f0bdc24091eecba3d8ce2918a4cc09fd4ea7f809e8b9c2c00931c8874f2caa1d5ec01e10042c8a389d24cdb0e85e43c27f135785e3e00278a7180127294105e8611986400343458a107c110fd3f4c78002355942b39e2018672a1abec55e9819d88bcf8ae411b03fd781899d112d9a488cd5400821c9066f36f24f966c86019962b89e48789ca403fd1e31806138a36d11335ca26180126395109e966870000d0d30040952383f84600129ea858c8d983001c672819beb0fc3ec63c28800190a818c18c019e0fd181fc80e038e191e899c00821cb076fb98db01220080b08073e2448913044c43e960b0f84400a22de2bf079fde20c50b642caf0014472a17bc5580100c350c0081224137e54e40880202c201cf336a06148030040586049e39e18c02dc6008070c093d981832c0c010161410788663a000988434088630c7022dfa60040113cd5cae7880619ca868f84482e01aee2a56591a11a12806bacb1ff4c3c0c17cd897b770e641febc0c4d92e919c3001c872217bef1055b8556100488203212d0ea52090ad208fd46a9e809e7d986400931c8876f287647555803c40b60405129a2d53724742ab2508fe468aa8555442027fa6700147294119e241ccc1e4182c9b12f4b2534192a8ff5e460627ecf69896f001c87281c3ff0e4204204946c046088c3f9650fe9c740408ec9bf92337a00390e54387dac49a9104284b38debf069fd6008cc90c200a23920a1e2cc8a002388360969e6200c27180dbdee1321010e042385d0106f39f8c867e93042910782e052f2b11418200418e543f792e52030123412a8e005212803cfe6010095e00ba27a8dab6007194b070fa960c7a20c024a363c2e35fd380889c112a10373036e00390e483078c79259699007c004212891cd80ce247f218c40012139d34b6899400829ca87af1ec63c51003f0090d031823948833812b1fa603f2004a7aa30d932801033960f9eb1609869304c9d8f719e2ddc07233e0304ff53c09893227ecbdb43e6c900a39c907cf30a6832b1179f15c8222a8607faf031321fb25b34911a01043920d1f900ae0121a0018a9204b880fd3002000f322cf984018672a183e12a00006bd4b0b1667fa4c4993b1ee33c5bb80e61827fa9e04c499af22f6d0f9b23a4c00a39c907afabd3132b1179f15c823607faf03133a225b349119a6801043920cde63d224a88b9e2ab303fae044988a25440dc889a9001c6724183e3091c89652f200b0003e2212888e867123f90c62000909434976d119400929ca87ef58b3afbdde49838704c1179763dc67b0609fea78131264c5d97b2dddd918e60051ce4c427e3ddcc982fc181bcd88bcfb303fd78189928d92cae588cb8c00821c9870f11eeac9051040dcd1173db03fae044921b252aac44b8800e33930d1e418c30c220080b0a083cab0c000160c0b7a5c50e004121a04a11c802904acfd81004a7aa13d23656c00719ca86cf2c0cf045002058503de5f))
  h (by decide +kernel)
private def qiA:=(pZB 15 (pZB 7 (pZB 3 (pZB 1 zNg (pZB 2 zEy (pZL (pZQ (pZA nPH nPB))))) (pZB 5 (pZB 4 (pZL (pZQ nPn)) (pZL (pZQ (pZA qYU nPr)))) (pZB 6 (pZL qp7) (pZL (pZQ (pZA (pZA qha nPQ) nPP)))))) (pZB 11 (pZB 9 (pZB 8 (pZL (pZQ (pZA (pZA (pZC (2) 6) nPE) nPN))) nPz) (pZB 10 (pZL (pZQ (pZA (pZA (pZA (pZA nPH (pZC (3) 12)) zGv) (pZC (-4) 18)) nP0))) nPv)) (pZB 13 (pZB 12 (pZL (pZQ zoJ)) Fe5) (pZB 14 (pZL (pZQ (pZA (pZA (pZA (pZA nPO nPP) nPj) nP0) nPt))) xp9)))) (pZB 23 (pZB 19 (pZB 17 (pZB 16 (pZL (pZQ (pZA qx7 zux))) (pZL (pZQ xco))) (pZB 18 zQe (pZL (pZQ (pZA nPE nPr))))) (pZB 21 (pZB 20 zMs (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPV zER) nPL) nPP) zou)) (pZQ (pZA (pZA (pZA zER nPB) (pZC (2) 14)) nPP))))) (pZB 22 (pZL (pZQ (pZA (pZA (pZA nPZ nPY) nPB) nPP))) (pZL (pZQ (pZA (pZA (pZC (-4) 4) nPE) nPR)))))) (pZB 27 (pZB 25 (pZB 24 (pZL (pZQ (pZA (pZA (pZA nPX (pZC (4) 4)) nPQ) nPM))) (pZL (pZQ (pZA (pZA nPU nPD) nPM)))) (pZB 26 (pZL (pZO (pZQ (pZA nPX nPM)) (pZQ (pZA nPd nPD)))) (pZL (pZQ (pZA nPg nPB))))) (pZB 29 (pZB 28 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA (pZA xud (pZC (-64) 5)) (pZC (14) 8)) nPE) (pZC (9) 10)) (pZC (-3) 11)) (pZC (-66) 12)) (pZC (-19) 13)) (pZC (-21) 15)) (pZC (-6) 16)) (pZC (52) 18)) (pZC (17) 19)))) nPf) (pZB 30 (pZL (pZO (pZQ qRs) (pZQ nPe))) zFM)))))
private theorem qO2 (c:Int.Internal.Linear.Context) (h:present c qiA):False:=
 sumFalse c qiA
  (WD 20 (jI 664212 0x181616011157f133f30aaa8c8e803c27a094) (WD 28 (jI 132227 0x746a) (WD 29 (jI 132484 0xd00045) (WD 30 (jI 934548 0x14eb8000481a8a0070404e1f8561fa850d802fe04d0) (WD 25 (jI 668309 0xbc6ce0001911a00e21fce3f61857b1649ac) (jI 668307 0x17959c00025403035fb0710ae32a803c9cc))))))
  h (by decide +kernel)
private def qnB:=(pZB 35 (pZB 17 (pZB 8 (pZB 4 (pZB 2 (pZB 1 zzz nP6) (pZB 3 VrD (pZL (pZQ zou)))) (pZB 6 (pZB 5 Vus zBs) (pZB 7 (pZL (pZQ zZJ)) (pZL (pZQ Fk4))))) (pZB 12 (pZB 10 (pZB 9 (pZL (pZQ Fts)) (pZL (pZQ FNd))) (pZB 11 nP9 (pZL (pZQ nP5)))) (pZB 14 (pZB 13 (pZL jMX) Flq) (pZB 15 (pZL (pZQ FeR)) (pZB 16 (pZL (pZQ Ftj)) jXY))))) (pZB 26 (pZB 21 (pZB 19 (pZB 18 Fak (pZL (pZQ (pZA (pZC (-2) 0) nPE)))) (pZB 20 jZ6 jUz)) (pZB 23 (pZB 22 jY4 xcD) (pZB 24 (pZL (pZQ qTy)) (pZB 25 zQe (pZL (pZQ nPw)))))) (pZB 30 (pZB 28 (pZB 27 Fcy (pZL (pZQ (pZA jUS zoJ)))) (pZB 29 (pZL (pZQ (pZA Fbs nPt))) (pZL (pZQ (pZA (pZA (pZA nPL (pZC (2) 16)) (pZC (-4) 19)) nPt))))) (pZB 32 (pZB 31 (pZL (pZQ (pZA (pZA (pZA (pZA (pZA nPU zSr) (pZC (4) 12)) (pZC (5) 14)) zM2) (pZC (-5) 20)))) jXN) (pZB 33 (pZL (pZQ jL8)) (pZB 34 jXP jMW)))))) (pZB 52 (pZB 43 (pZB 39 (pZB 37 (pZB 36 qKK (pZL (pZO (pZQ (pZA (pZA nPA qpS) nPn)) (pZQ (pZA nPF nPC))))) (pZB 38 jOb jTc)) (pZB 41 (pZB 40 (pZL (pZO (pZQ nPG) (pZO (pZQ (pZA nPU nPJ)) (pZO (pZQ nPK) (pZO (pZQ (pZA nPS nPD)) (pZO (pZQ (pZA nPA nPE)) (pZO (pZQ (pZA nPA nPQ)) (pZO (pZQ xbp) (pZO qUf (pZQ (pZA nPd nPg))))))))))) (pZL Fad)) (pZB 42 (pZL (pZQ Fbr)) (pZL (pZO (pZQ (pZA nPU nPJ)) (pZQ (pZA nPd nPR))))))) (pZB 47 (pZB 45 (pZB 44 (pZL qDZ) zAD) (pZB 46 zFM (pZL FZA))) (pZB 49 (pZB 48 ztM (pZL (pZO (pZQ (pZA nPU nPN)) (pZQ (pZA nPd nPP))))) (pZB 50 nPf (pZB 51 (pZL (pZO (pZQ (pZA (pZK 6) nPt)) (pZQ (pZA zv8 zoJ)))) qdP))))) (pZB 61 (pZB 56 (pZB 54 (pZB 53 (pZL xfA) zF6) (pZB 55 (pZL jRG) (pZL (pZO (pZQ (pZA (pZA (pZA (pZA nPS (pZD 0)) (pZC (2) 7)) nPG) nPR)) (pZQ (pZA (pZA (pZA xni zVl) nPB) nPJ)))))) (pZB 58 (pZB 57 (pZL (pZO (pZQ (pZA qRs nPV)) (pZQ (pZA nPe nPb)))) (pZL nPEP)) (pZB 59 (pZL (pZO (pZQ (pZA nPX nPV)) (pZQ (pZA nPm nPb)))) (pZB 60 (pZL (pZO (pZQ (pZA (pZK 15) nPt)) (pZQ (pZA (pZN (pZK 16)) zoJ)))) (pZL (pZO (pZQ (pZA (pZK 16) nPt)) (pZQ (pZA (pZN (pZK 17)) zoJ)))))))) (pZB 65 (pZB 63 (pZB 62 (pZL (pZO (pZQ (pZA (pZK 12) nPG)) (pZQ (pZA qzu nPB)))) zGX) (pZB 64 (pZL (pZO (pZQ (pZA nPq nPN)) (pZQ (pZA nPs nPP)))) (pZL xpl))) (pZB 67 (pZB 66 zWq (pZL (pZO (pZQ (pZA (pZK 6) nPr)) (pZQ (pZA zv8 nPn))))) (pZB 68 (pZL (pZO (pZQ nP0) (pZQ (pZA nPA zou)))) (pZB 69 zHV (pZL qSI))))))))
private def bKN:=tree85 WD (fun _=>(WS 12 2 0)) (fun i=>[(WS 12 2),((fun t=>jI (t%268435456) (t >>> 28))),(WS 13 3),(WS 14 3)].getD i (WS 12 2)) (WS 12 2) 7 1 2
private theorem qRk (c:Int.Internal.Linear.Context) (h:present c qnB):False:=
 sumFalse c qnB
  (WD 39 (WS 12 2 0x84e82e) (WD 39 (jI 398471 0x16410ec14093) (WD 39 (WD 42 (jI 398471 0x17010ec14093) (WD 43 (jI 132484 0x802788) (WD 40 (jI 1411 0x36c3) (bKN 0xa0a0a0b0b4e4e8e090c578bfbc01f88e808a8da25269fcd90809491825b7c40d9001887281abd06241320500ab91edfc07639dc0e5062e2f004d6a86515ff9f2381c227f51842805f5e586da008314b08af78627a7c2fe1f7428110b12e694724f4408899604ab7c088d9000c24920c9fc0133201a00c0d08083e3a1c5e3bc701d91b04a088c38a391c597b87197f592040e28bc0565380410a58407a0c482640a01578565f65f01d8d0d2cdc12f13a8411e12f1ff3c8c0c12efd4401b59c1bd3e40125296111ec4ed6a147c7ce308c0312c3728487f81466300c25187c25180404ea9ae360580024a92a21bf80d1ee79c10ba0044284b2d206c7f901002320c690246203f8004992483a7a0c482640a01574fbff31088044a1b192899dc2201148ac04aabe10159000e44920d1e82d2161058055d724f051cc0524463248b1053a442fef1014052bcf866858200418e48367a8312f3028330acd54725c38b25014900883458d6277dabf558940511d562949c5823500a31c9882f6410044f86fe80b093329792300c348a079ed025266c718c80037708b98e76fd6200486b186ce700184726183da92921b05f382361d9000d0d007fcff8000d044d154bb10f60028ce50317b725252525713e8a9c71c73200123acddbf800121745cce33c00619c985efc011952802470c3004048a059eb29281896004090e083e12a06a20a00afc2540b040d015f7019c84c810e021000fc63004038b06de60444c181001418b060080b140cbd29292929b8f13f5cb1e39c880929db37b7f8202486c94b9b371030600390e4c357911e384286780102c3824fc011952802470c3004048a059f095090031e12884881a80afc2540b040d015f84a82e018f9e3f71c2f200145c22e639dbf064e200264212659786ce70018472c1bbd919963a2f5e0e12324221387a4c198976d3f5312010911a48a52c91680494e4c3c7880227c37f405849994bc918061a4503cfe2023c18c1d8905917aa60dcbf8830fe83cc2c4b844bf800e13920d5e5c12e0a6db222112062aa033810c817f44021b9281024dae6e6c2020a72a1e3c9c5c744110042385d5bcd6a27f3d0107809c780bc12f6b11418200418e503c7a0c482640a01575e6012b8b84b900c0e002215410933b1fa3100022ad25cd132801043930d9ec47c258077566520b22f40a224ff6111f40492aaea488825001c272a1b3d06241320500abb8e8822008470bab794fc6413f498fa020f05c021c25ed622830400831ca078f585a5f70b2212164bb4a43c9e8798489a2e12dbe08a00c13920b9e82d2161058055c75e377248472492747b21867170dcfea712409262d97a5bb6558b080498e4c3e7c2840000c785084e018e5f)))) (WD 39 (WS 12 2 0x84e80c) (WD 42 (jI 398471 0x17010ec14093) (WD 49 (WS 13 3 0x418904c814) (WD 39 (WD 43 (bKN 0x666c2fade4fe6a11812160be88f9ff1044b82e4b9628d9c6200c23950d1ec8b05e119c4014751a2383010601469140ebe17c0ec08190c2214020c02016241b7cbd66c24723c39408c00928d812e0092d1fd38880812cfa11db3c8dd00821cb07ef878ce200a0eb911c600a3488061e09) (bKN 0xb0b4f0f8ef814e48b4c124e8f64b032283119e3d4e24812589af7583650020c7241d3d414141414141d1c2a7c88cb11f01dc50151108cdc0401713cdb3cc60b88a0290d9be19a18c00598e504278b3d8125d25c076000004c44a24500606447249a786400024469015b488009294b084f4794338e0438024217358706271001310424c495a091c87900e23940ddfdf64834c924e8f64b032283119e3d4e24812589af7583650020c7241bbca5f220204b8804791251b200075013f56bd3888090b5b025a33e2080590e483e790025cc29415832b12f4208a553fd7898191fb4bb4e08d00721c906af850800018faf916409710f11251b28060758bd388809116c25d036002487241a3cdb0c000160c0b7b93a2447297dbfcc848e04344173c11bbf0901192c84a4461113880081a4906ef2499712e02fbfb048c024a210b63246c92dc40009512d0c6ca5800e23950ede71c32e02fcfec4121c08470bab7af029888020f03907024ba10ab1140c10024c72a21bc63c05f9fec911a6092747b2581911062369c49024b1317bac12ca00518e483d7a0b485841601576cbf3d75911201250b620c1f1ff04046c2c6c5896ae00873800c43960d9ea0d4b87c41f4171048055c93c1485244631cc122c41f2442fef1014052bcf866858200418e48367b2342f0ebcfc636e7145102101081c21d2190c1460669f28288100084609aa2422900c49c988cf6611ceebc6ee492249d1ec8619c5c373fa9c4902498b65e96ed9562c201263930f9f1001472e42008070c08bd29292929b9414141294140f13f5cb1e39c880929db37b7f8202486c94b9b371030600390e4c3578c418a606b80102c3822fe04b878047a1c29e4002390008ca12311c996245f4000024258d29d8c61a2328012539711df939691dc16f1a6410025286b3382547f0000252575a60d965001c672a1cbcf13f5cb1e39c883f91251b66f6ff040490d9297366e2080390e4c357c2840000c7472192308287004048804dee18f32f661a8f0e722424a169c0e25704b47f2630e220204b243a738372ad0020872e21bcf92e12e6bae21c841421609408a3f2ce0951fa2d20004a516a1c1b2ca00388e5c3f7a5c25c62a386320201084a120415855448be561000024305c23459400729cb87cf4850505050507097997b36d4788b9101352b3807143825a3f925871101025921d45c1b95e8010439710dee410296060080b0a083d0f31210c91a45de166f18feb890247da525089e20030ce4c307a5c04f23897a01f20224512003c4746724be864000244a100b92e8a7348ca009294b088f1c1e8e14e441fc88a95b1bb7f8202446c94a99b28200e43920c5f0a1000031c8f11e4821923485de0eafeb8902486c94a3c112e20038ce48317c2442500c784a81a882802bf09502c1034057e12a0b8063983a050844180202c3024f36c3000058302de57)) (WD 39 (WS 12 2 0x84e814) (WD 39 (WS 12 2 0x84e800) (WD 39 (bKN 0x353608f87997f2d4146ce0a51023e125fc8c8a051f817cfc040914533315100829cb080f5a3cefb11aa04946c803c5527c101292504b6388200c43920b9eac75f2ddc9228e4124e8f6430ce270de2f5389204918b62f49bb62ac584028c726203d9213f1ec077e1918486020c028d2281c7a5da38e7c51c398039a0121a04b89523c00009488c236ce46d00719ca872f477da8015a0121ab4ca87e08b000488e2445036813300c33950c9e0b) (WD 36 (bKN 0xd4b4e4e0e8479bfefc01f8e23920c2e179a2120ce2897fe0e038223f94e085499d83350020c72c223e3e20f08febc01f8a229a21198e010e68bfc140518c5108c330255326409da00498e58457ba3c3d3e5fcf388446a1b1003c2a49e820114894095638406c80062249064fe0099900d0060684041eb210b2ecb80ec2001f10b09511319470963fb20012a1e02b1b6001c452c1dbd6a65f07f87b7c01f8c46447858dc0644698892e8ff8301812f22c4b81bca2200494e58467bb5a851f1f38c231ac3728487f81466300c25187c25180404e90c46b8d81a00092a4a886f8e3af7f388446a1b1b046e87f41008c96237012908e0275001044920ddf3dfc7fe62111a86c400f0aa44022912809551c202b2001c892419bd58f92e01f91e92f4040a4044a7e823a2549250f0c8000488a100b897007d83486700514a58467a525252537425e5270cf3de788bf88408418e09d0e002318a285e1393a0400405e08e4adf2450cf000b3a4a896f684202bb8f823e8f25e4040c85454651c3c000121042485da68b3800e43950ede94e3e1cd1e5cc808091ab1bb878000442c849cb57241c001c872619bdc51c1de8f30e40818286b208850f00008242caca1b893c4038ce54367dec04f83d246842115e0389d252c18791ba2f288f722100417891100bc8004e2930a00a394b096f84a848018f0950351090057fb8e703401812100e7c2541700c76c685e58a2f599020d0543249a07ec80003438d23253b3666800c33960d5e949494950c5daf01df181c98a10e2020102b140e3d812a01ba20c7840e8480474e1dc27a7748fe4208411c474d9918f649413fa104c02713048fc9b57148051ce5c4f7ac0ce840278be380bd63d0dc0080912adac1e80a0104a231e899c00821ca878f223c70850cf0020587049e3392b95e9c11cb898004050aae3a170014204450a619b1ce001869281c3c40e033bb833384f2273d4f31211800820839821c03a66695c4fcf0100102b87f1111514805a0e584f7de2bbe0ed726600822a105008f0a3c00020916ad628e7880619ca86af84a848018f0950351090057fb8e703401812100e7c2541700c77e17a03793dd3ca8cc1861d23b4c103bcf20423cc28925b459ae801033920e9ecd00c12019dc1a166b2790b606082090dc3d268cc88519d4c880412332c681c88b4028a72a223c4f617e5b1c027c10909fd05a63810c028ce382578cf481271040020243824f80688284828b85fc5812c1209f681642800a348c081f0d99190ed0419231000809140b3d9c10806472e3e260010341aa8ee84088a14033639c0030d2483279009845c2fe2c0960904fac040b2140051a4704af9c60217f16c3a6041209f68164c800a348d08de33d2049c410008090e093d5980eecf8333398cc592f40bdff075c22741f274013967079fe00304e583778e0c63f2041a1ab00e97e003f8002c0564fbca7880619c985ef31df5872041a1aa768fc3283f062c001314620ec1584328a91cf100e33960f1e57) (WD 68 (bKN 0x7e80585a66ba4fbbed1485a2ed29d27c41226b04a92be08a00c23920b5ee4e1148f97edf38c2312c37190100ac9fe3710c0317c4b0258c46b044366001ca92a1f3eaf94540438840505098c01816281b7ba3e5fcf388444a2b1003c2a49e820114894095638406c80062249064f1f585ece3938f97007e1084441221c10970f8ea1c12d7810041c08b5013cc98a444f80146396131ee3865c03f9ce7f620884713ab7af0620083c0e41c05e04ba10ab1140cb0024c72a213d3dfc7fe6211128ac64a2691008a4460252112f84057400391248347a0b485841601578b82480de3f27d4641685d99811427f808051f4cdccd800e13940d1e3982175e70842228963284043fa78010f00f0f00018429f1d86c60020a9281ebd798159615301bff483e0f11c4725caf3b0445c3ff0701cc4391160a091cd979c040518e4c417d80977083c7106404088952c4fd9fc000241682832054c00721c986af6611247c25c7331905a1768a48ff2121f413927a91c1ba00e13930cded4b0435e11e014750c0a238c01469120dbe0129292a18ef0f6d020e60150a980185624197a5253411833a2017c46ba49c93c01028ea08d021fd0004b38186c99c00819ca072f6c5c33a2013cbe702f78e4dc01028aa8bd3fa060209898c6cb3800e33950e5fae23f840b218448321000c29180d3c47033a0805723d9d24724b80080620222a08ea45f500484a1c03688ce00494e54417b72ca4a06258010243820f4619902011e35ad24e67000402088548c9227c51300121b18033473001063950fdf0950351050057e12a05820680afc2541700c74a4a4a863bc3db4083980542a60061589065e9494d83392b95e9c11cd858004050aadfa170014204450a619b1ce001869281c3c67a40938820010121c127aade4c880202c201cf6e594940c4b0020487041e50952f344084214c0080b120bbe12a06a20a00afc2540b040d015f84a82e018eda0980fe348862125c00807180cbd9a01b06013efae64f855e8452164be13fd44983e498018a3671880308e54367ab380ce5247c25cab31905a17a051127fb088fa02495575244480709ca870f58403bf03dbaba0209155159043fa0011148ac13d01358a1919901033940e5faea1f840b218448321000c29180d3da019ef9f0a586044494ad413fc801160f160006e849cc0310e50347b59e0f60a81048aa95902aa0fe8003c8ac27a05ae4cc80719ca066f27171d10442389d5bcd6a27f3d0107809c780bc12e842ac45065801063940f1e51) (bKN 0xacb9a7848924e9764b03224188c9d09fd9060902489f65eeb05790024c7241cbda96169c9d1f06adf029c44494ac803c5527a711012934b63881b200310e48317b827bbf57cc422250d8cc0c1b24f1b0384402291a5251c0668006224a06ef42f0079c74e380ec2212212238248b4164499c25af1642010e08b50138cb293d80146296121e87971c197b9fcc40882384e96f2f014c220040f01c81c04972105584501960024c92a22bc6a93effcc42225158801e153b8440229192aa384056400391248347a0b485841601578421004fec8dd3851320c20c42845242c31025ae210b7ca204180182104d66944c611f800168395135ec9880ff1591ae0881048aa457ea08002c4252c4ab20e39e2018672a1abdc0bf72c78c724495117bc51dbf9171c48124364a58df0113060038ce54387a525252525371e27eb963c739111153b66f6ff040490d9297366e2060c00721c986af13e13e4163c63908844a6b099ec61c4c9fd6c4201098a1b40b1c90d5800e5397101f3e89351e22e42211981496871438991fd1c420109890da0517242ab0020a72c1fbdc82052c0c010161410798b7840a58180202c3024f84a816081a02bf09505c031d001debb751101022255827e201f8a30001a2a1e10371005200310e58387b3404264cd9c89c053a774264268768ee9382046866f693fe27a098bd94f8026a76ddc80cc5d00b494a89af6458873e892019ccbd6ba10442389d5bd13f499083c0e41c092e842ac45101263940fdf0be076040c86110a01060100b120dbf07019f1c1281fcaa2320b42f4327fb088fb23513f22680384e50347a33f80cf7325fcb5051294488f4497f84b051f817cfc5228a3315100829ca07af8841e3600a074e4438600a3588069e2f)))))))))))))
  h (by decide +kernel)
theorem xy1
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (hp:HPass (2*g) u n ht)
 (hh3:g=0-> u%4=3-> -1<=ht)
 (tl:-2<=tw)
 (tc:-((e-u)%4)<=tw)
 (tn:u=0-> 0<n-> 4*((e+n)/4)-e<=tw)
 (va:v=1-> a=1)
 (mm:Mid72 i k r e w g a M):
 0<=19*k+21*r-7*e-17*w-9*g+66*i-14*b-52*v+4*a-4*(a%2)+(1*D)+8*(g-g%8)+3*ht+6*(if 0<g then e else 0)+6*tw+M:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 obtain ⟨hl,h0,h1,hs,hn⟩:=hp
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f5:0 <= e:=by clear*-en;omega
  have f6:0 <= 1+(-e):=by clear*-eu;omega
  have f7:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f8:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f9:0 <= r:=by clear*-rn;omega
  have f10:0 <= i+k:=by clear*-ki;omega
  have f11:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f12:0 <= a:=by clear*-an;omega
  have f13:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f14:0 <= (-4)*(z/4)+z:=by clear*-zd;omega
  have f15:0 <= (4)*(z/4)+(-z):=by clear*-zd;omega
  have f16:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f17:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f18:0 <= D+(-2)*(u/2)+u:=by clear*-lo;omega
  have f19:0 <= 1+(2)*(u/2)+(-u):=wfD _
  have f20:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f21:0 <= (-4)*(u/4)+u:=zaV _
  have f22:0 <= 3+(4)*(u/4)+(-u):=wwP _
  have f23:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f24:0 <= g:=by clear*-g0;omega
  have f25:0 <= (-g):=by clear*-g0;omega
  have f26:0 <= i+r+(-w):=by clear*-wi;omega
  have f27:(0 <= (-v)\/0 <= (-2)+r):=by clear*-z3 ii vn iv;omega
  have f28:0 <= 3+(4)*((e-u)/4)+(-e)+u:=wwp _ _
  have f29:0 <= 2+tw:=by clear*-tl;omega
  have f30:0 <= (-4)*((e-u)/4)+e+tw+(-u):=by clear*-tc;omega
  have f31:0 <= 2+ht:=by clear*-hl;omega
  have f32:(0 <= (-1)+(-4)*(u/4)+u\/0 <= ht):=by clear*-h0 g0;first | omega | (by_contra! tmp;have a0:=h0 (by omega) (by omega);omega)
  have f33:(0 <= 2+(4)*(u/4)+(-u)\/0 <= 1+ht):=by clear*-hh3 g0;first | omega | (by_contra! tmp;have a0:=hh3 (by omega) (by omega);omega)
  have f34:0 <= M+i:=by clear*-mr;omega
  have f35:(0 <= (-1)+(-k)\/(0 <= (-1)+k\/(0 <= (-r)\/(0 <= (-2)+r\/(0 <= (-1)+g\/(0 <= (-1)+(-g)\/(0 <= (-1)+(-w)\/(0 <= (-1)+w\/(0 <= (-1)+(-i)\/(0 <= (-1)+i\/0 <= (-2)+M)))))))))):=by clear*-mz;first | omega | (by_contra! tmp;have a0:=mz (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f36:0 <= (-1)+(-8)*(a/2)+(-D)+(-M)+(-64)*(g/8)+(14)*b+(7)*e+(9)*g+(-3)*ht+(-66)*i+(-19)*k+(-21)*r+(-6)*tw+(52)*v+(17)*w:=by clear*-bad g0;omega
  have f37:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f38:(0 <= (-1)+(-(g/8))\/0 <= (g/8)):=weD _
  have f39:(0 <= (-tw)\/0 <= (-1)+tw):=wdz _
  have f40:(0 <= (-1)+(-((r-e)/2))\/0 <= ((r-e)/2)):=weD _
  have f41:(0 <= 1+(-k)\/0 <= (-2)+k):=wc0 1 (-2) _ rfl
  have f42:(0 <= (-v)\/0 <= (-1)+v):=wdz _
  have f43:(0 <= 1+(-w)\/0 <= (-2)+w):=wc0 1 (-2) _ rfl
  have f44:(0 <= (-b)\/0 <= (-1)+b):=wdz _
  have f45:(0 <= (-i)\/0 <= (-1)+i):=wdz _
  have f46:(0 <= (-2)+(-tw)\/0 <= 1+tw):=wc0 (-2) 1 _ rfl
  have f47:(0 <= (-w)\/0 <= (-1)+w):=wdz _
  have f48:(0 <= 1+(-r)\/0 <= (-2)+r):=wc0 1 (-2) _ rfl
  have f49:(0 <= (-e)\/0 <= (-1)+e):=wdz _
  have f50:(0 <= ((e-u)/4)+(z/4)\/0 <= (-1)+(-((e-u)/4))+(-(z/4))):=by clear*-;omega
  have f51:(0 <= 2+(-r)\/0 <= (-3)+r):=wc0 2 (-3) _ rfl
  have f52:(0 <= (-(u/4))+(z/4)+b+(-2)*i+(-r)+w\/0 <= (-1)+(u/4)+(-(z/4))+(-b)+(2)*i+r+(-w)):=by clear*-;omega
  have f53:(0 <= (-1)+(-w)\/0 <= w):=weD _
  have f54:(0 <= (u/4)+(-(z/4))+(-i)+(-k)+(-w)\/0 <= (-1)+(-(u/4))+(z/4)+i+k+w):=by clear*-;omega
  have f55:(0 <= (-k)\/0 <= (-1)+k):=wdz _
  have f56:(0 <= (-((r-e)/2))\/0 <= (-1)+((r-e)/2)):=wdz _
  have f57:(0 <= (-2)+(-((e-u)/4))+(-(u/4))\/0 <= 1+((e-u)/4)+(u/4)):=by clear*-;omega
  have f58:(0 <= (-1)+(2)*(u/4)+(-(u/2))\/0 <= (-2)*(u/4)+(u/2)):=by clear*-;omega
  exact qIA (pZB 11 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZB 4 (pZL M) (pZL (g/8))))) (pZB 8 (pZB 6 (pZL ((r-e)/2)) (pZB 7 (pZL ((e-u)/4)) (pZL (u/4)))) (pZB 9 (pZL (u/2)) (pZB 10 (pZL (z/4)) (pZL a))))) (pZB 17 (pZB 14 (pZB 12 (pZL b) (pZB 13 (pZL e) (pZL g))) (pZB 15 (pZL ht) (pZB 16 (pZL i) (pZL k)))) (pZB 20 (pZB 18 (pZL r) (pZB 19 (pZL tw) (pZL u))) (pZB 21 (pZL v) (pZB 22 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨⟨f21,f22⟩,⟨f23,f24⟩⟩,⟨⟨f25,f26⟩,⟨f27,f28⟩⟩⟩⟩⟩,⟨⟨⟨⟨f29,⟨f30,f31⟩⟩,⟨⟨f32,f33⟩,⟨f34,f35⟩⟩⟩,⟨⟨⟨f36,f37⟩,⟨f38,f39⟩⟩,⟨⟨f40,f41⟩,⟨f42,f43⟩⟩⟩⟩,⟨⟨⟨f44,⟨f45,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,f50⟩⟩⟩,⟨⟨⟨f51,f52⟩,⟨f53,f54⟩⟩,⟨⟨f55,f56⟩,⟨f57,f58⟩⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f5:0 <= 1+(-e):=by clear*-eu;omega
  have f6:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f7:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f8:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f9:0 <= a:=by clear*-an;omega
  have f10:0 <= z:=by clear*-zn;omega
  have f11:0 <= (-4)*(g/4)+g:=by clear*-gd;omega
  have f12:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f13:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f14:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f15:0 <= D+(-2)*(u/2)+u:=by clear*-lo;omega
  have f16:0 <= (-2)*(u/2)+u:=zAL _
  have f17:0 <= 1+(2)*(u/2)+(-u):=wfD _
  have f18:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f19:0 <= (-4)*(u/4)+u:=zaV _
  have f20:0 <= 3+(4)*(u/4)+(-u):=wwP _
  have f21:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f22:(0 <= i+r+(-w)\/(0 <= (-e)+(2)*g+(2)*i+r+(-2)*w\/0 <= 4+(-4)*e+(8)*g+(10)*i+(8)*r+(-10)*w)):=by clear*-ml;omega
  have f23:0 <= (-4)+g:=by clear*-ge gd;omega
  have f24:0 <= (-1)+(g/4):=by clear*-ge gd;omega
  have f25:0 <= (-z):=by clear*-zz;omega
  have f26:0 <= e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f27:0 <= (-g)+r:=by clear*-far;omega
  have f28:(0 <= i+r+(-w)\/0 <= (-a)+(-2)*g+r+w):=by clear*-far;omega
  have f29:(0 <= i+r+(-w)\/0 <= a+(2)*g+(-r)+(-w)):=by clear*-far;omega
  have f30:0 <= 3+(4)*((e-u)/4)+(-e)+u:=wwp _ _
  have f31:0 <= 2+tw:=by clear*-tl;omega
  have f32:0 <= (-4)*((e-u)/4)+e+tw+(-u):=by clear*-tc;omega
  have f33:0 <= 2+ht:=by clear*-hl;omega
  have f34:(0 <= 3+(-g)\/(0 <= (-5)+g\/(0 <= (-u)\/(0 <= (4)*(u/4)+(-u)\/(0 <= (-2)+(-4)*(u/4)+u\/0 <= ht))))):=by clear*-hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f35:(0 <= (-v)\/0 <= 1+(-a)):=by clear*-va ii iv vn;first | omega | (by_contra! tmp;have a0:=va (by omega);omega)
  have f36:0 <= M+i:=by clear*-mr;omega
  have f37:(0 <= (-1)+(-e)\/(0 <= (-1)+e\/(0 <= (-1)+(-i)\/(0 <= (-1)+i\/(0 <= 1+(-a)\/(0 <= (-3)+a\/0 <= (-2)+M)))))):=by clear*-me;first | omega | (by_contra! tmp;have a0:=me (by omega) (by omega) (by omega);omega)
  have f38:0 <= (-1)+(-8)*(a/2)+(-D)+(-M)+(-64)*(g/8)+(14)*b+e+(9)*g+(-3)*ht+(-66)*i+(-19)*k+(-21)*r+(-6)*tw+(52)*v+(17)*w:=by clear*-bad ge;omega
  have f39:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f40:(0 <= 1+(-((r-e)/2))\/0 <= (-2)+((r-e)/2)):=wc0 1 (-2) _ rfl
  have f41:(0 <= (-2)+(-((e-u)/4))\/0 <= 1+((e-u)/4)):=wc0 (-2) 1 _ rfl
  have f42:(0 <= 2+(-(u/2))\/0 <= (-3)+(u/2)):=wc0 2 (-3) _ rfl
  have f43:(0 <= 3+(-k)\/0 <= (-4)+k):=wc0 3 (-4) _ rfl
  have f44:(0 <= 1+(-(g/4))\/0 <= (-2)+(g/4)):=wc0 1 (-2) _ rfl
  have f45:(0 <= (-i)\/0 <= (-1)+i):=wdz _
  have f46:(0 <= 1+(-(u/4))\/0 <= (-2)+(u/4)):=wc0 1 (-2) _ rfl
  have f47:(0 <= (-1)+(-D)\/0 <= D):=weD _
  have f48:(0 <= (-(u/4))\/0 <= (-1)+(u/4)):=wdz _
  have f49:(0 <= (-4)+(-(a/2))+(-2)*((e-u)/4)+(-g)+r\/0 <= 3+(a/2)+(2)*((e-u)/4)+g+(-r)):=by clear*-;omega
  have f50:(0 <= (-(u/2))\/0 <= (-1)+(u/2)):=wdz _
  exact qPh (pZB 11 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZB 4 (pZL M) (pZL (g/8))))) (pZB 8 (pZB 6 (pZL ((r-e)/2)) (pZB 7 (pZL ((e-u)/4)) (pZL (u/4)))) (pZB 9 (pZL (u/2)) (pZB 10 (pZL a) (pZL b))))) (pZB 16 (pZB 13 (pZB 12 (pZL e) (pZL g)) (pZB 14 (pZL ht) (pZB 15 (pZL i) (pZL k)))) (pZB 19 (pZB 17 (pZL r) (pZB 18 (pZL tw) (pZL u))) (pZB 20 (pZL v) (pZB 21 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25,⟨f26,f27⟩⟩,⟨f28,⟨f29,f30⟩⟩⟩,⟨⟨f31,⟨f32,f33⟩⟩,⟨⟨f34,f35⟩,⟨f36,f37⟩⟩⟩⟩,⟨⟨⟨f38,⟨f39,f40⟩⟩,⟨f41,⟨f42,f43⟩⟩⟩,⟨⟨f44,⟨f45,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,f50⟩⟩⟩⟩⟩⟩
 ·have hn:=hn (by omega) (by omega)
  have tn:=tn (by omega) (by omega)
  simp only [if_pos (show 0<g by omega)] at bad
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f5:0 <= 1+(-e):=by clear*-eu;omega
  have f6:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f7:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f8:0 <= r:=by clear*-rn;omega
  have f9:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f10:0 <= a:=by clear*-an;omega
  have f11:0 <= z:=by clear*-zn;omega
  have f12:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f13:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f14:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f15:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f16:0 <= (-4)+g:=by clear*-ge gd;omega
  have f17:0 <= (-1)+(g/4):=by clear*-ge gd;omega
  have f18:0 <= e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f19:0 <= (-u):=by clear*-near;omega
  have f20:(0 <= (-a)+(-2)*g+n+r+w\/0 <= (-2)*g+i+(2)*n+r):=by clear*-near;omega
  have f21:0 <= D+(-g)+i+r:=by clear*-near;omega
  have f22:0 <= (-4)*((e+n)/4)+e+tw:=by clear*-tn;omega
  have f23:0 <= 3+(4)*((e+n)/4)+(-e)+(-n):=by clear*-tn;omega
  have f24:0 <= 2+ht+(-n):=by clear*-hn;omega
  have f25:(0 <= 3+(-n)\/0 <= (-3)+ht):=by clear*-hn;omega
  have f26:0 <= M+i:=by clear*-mr;omega
  have f27:0 <= (-1)+(-8)*(a/2)+(-D)+(-M)+(-64)*(g/8)+(14)*b+e+(9)*g+(-3)*ht+(-66)*i+(-19)*k+(-21)*r+(-6)*tw+(52)*v+(17)*w:=by clear*-bad ge;omega
  have f28:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f29:(0 <= (-1)+(-((r-e)/2))\/0 <= ((r-e)/2)):=weD _
  have f30:(0 <= (-((e+n)/4))\/0 <= (-1)+((e+n)/4)):=wdz _
  exact qO2 (pZB 10 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZB 4 (pZL M) (pZL ((e+n)/4))))) (pZB 7 (pZB 6 (pZL (g/8)) (pZL ((r-e)/2))) (pZB 8 (pZL a) (pZB 9 (pZL b) (pZL e))))) (pZB 15 (pZB 12 (pZB 11 (pZL g) (pZL ht)) (pZB 13 (pZL i) (pZB 14 (pZL k) (pZL n)))) (pZB 18 (pZB 16 (pZL r) (pZB 17 (pZL tw) (pZL u))) (pZB 19 (pZL v) (pZB 20 (pZL w) (pZL z)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,f10⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨⟨f15,f16⟩,⟨f17,f18⟩⟩,⟨⟨f19,f20⟩,⟨f21,f22⟩⟩⟩,⟨⟨⟨f23,f24⟩,⟨f25,f26⟩⟩,⟨⟨f27,f28⟩,⟨f29,f30⟩⟩⟩⟩⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have f0:0 <= i:=by clear*-ii;omega
  have f1:0 <= b:=by clear*-bn;omega
  have f2:0 <= (-b)+i:=by clear*-bi;omega
  have f3:0 <= v:=by clear*-vn;omega
  have f4:0 <= 1+(-i)+(-v):=by clear*-iv;omega
  have f5:0 <= e:=by clear*-en;omega
  have f6:0 <= 1+(-e):=by clear*-eu;omega
  have f7:0 <= (-2)*((r-e)/2)+(-e)+r:=by clear*-er;omega
  have f8:0 <= (2)*((r-e)/2)+e+(-r):=by clear*-er;omega
  have f9:0 <= (-b)+(3)*i+(2)*k+(-4)*v+(-w):=by clear*-so;omega
  have f10:0 <= a:=by clear*-an;omega
  have f11:0 <= z:=by clear*-zn;omega
  have f12:0 <= (-4)*(g/4)+g:=by clear*-gd;omega
  have f13:0 <= (4)*(g/4)+(-g):=by clear*-gd;omega
  have f14:0 <= (-k)+r+u+(-w)+(-z):=by clear*-ord;omega
  have f15:0 <= k+(-r)+(-u)+w+z:=by clear*-ord;omega
  have f16:0 <= D+(-2)*(u/2)+u:=by clear*-lo;omega
  have f17:0 <= 1+(2)*(u/2)+(-u):=wfD _
  have f18:0 <= (-2)*(a/2)+a:=zAL _
  have f19:0 <= 1+(2)*(a/2)+(-a):=wfD _
  have f20:0 <= (-4)*(u/4)+u:=zaV _
  have f21:0 <= 3+(4)*(u/4)+(-u):=wwP _
  have f22:0 <= 1+(-(g/4))+(2)*(g/8):=by clear*-gd;omega
  have f23:0 <= (-4)+g:=by clear*-ge gd;omega
  have f24:0 <= (-1)+(g/4):=by clear*-ge gd;omega
  have f25:0 <= (-z):=by clear*-zz;omega
  have f26:0 <= e+(-v):=by clear*-ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f27:0 <= (-a)+(-2)*g+r+w:=by clear*-high;omega
  have f28:0 <= a+(2)*g+(-r)+(-w):=by clear*-high;omega
  have f29:0 <= i+(2)*r+(-4)*v+(-w):=by clear*-high;omega
  have f30:0 <= 2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear*-high;omega
  have f31:(0 <= (-v)\/0 <= 1+(-a)):=by clear*-high ii iv vn;omega
  have f32:0 <= 3+(4)*((e-u)/4)+(-e)+u:=wwp _ _
  have f33:0 <= 2+tw:=by clear*-tl;omega
  have f34:0 <= (-4)*((e-u)/4)+e+tw+(-u):=by clear*-tc;omega
  have f35:0 <= 2+ht:=by clear*-hl;omega
  have f36:(0 <= (-1)+(-4)*(u/4)+u\/0 <= 1+ht):=by clear*-h1;first | omega | (by_contra! tmp;have a0:=h1 (by omega);omega)
  have f37:(0 <= 3+(-g)\/(0 <= (-5)+g\/(0 <= (-u)\/(0 <= (4)*(u/4)+(-u)\/(0 <= (-2)+(-4)*(u/4)+u\/0 <= ht))))):=by clear*-hs;first | omega | (by_contra! tmp;have a0:=hs (by omega) (by omega) (by omega);omega)
  have f38:0 <= M+i:=by clear*-mr;omega
  have f39:(0 <= (-g)\/(0 <= 2+(-r)\/(0 <= (-e)\/(0 <= (-2)+e\/(0 <= (-1)+a\/(0 <= (-1)+(-a)\/(0 <= (-1)+(-i)\/(0 <= (-1)+i\/0 <= (-3)+M)))))))):=by clear*-mt;first | omega | (by_contra! tmp;have a0:=mt (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f40:(0 <= (-1)+(-e)\/(0 <= (-1)+e\/(0 <= (-1)+(-i)\/(0 <= (-1)+i\/(0 <= 1+(-a)\/(0 <= (-3)+a\/0 <= (-2)+M)))))):=by clear*-me;first | omega | (by_contra! tmp;have a0:=me (by omega) (by omega) (by omega);omega)
  have f41:0 <= (-1)+(-8)*(a/2)+(-D)+(-M)+(-64)*(g/8)+(14)*b+e+(9)*g+(-3)*ht+(-66)*i+(-19)*k+(-21)*r+(-6)*tw+(52)*v+(17)*w:=by clear*-bad ge;omega
  have f42:(0 <= 2+(-r)\/0 <= (-3)+r):=wc0 2 (-3) _ rfl
  have f43:(0 <= 1+(-((r-e)/2))\/0 <= (-2)+((r-e)/2)):=wc0 1 (-2) _ rfl
  have f44:(0 <= 1+(-(g/4))\/0 <= (-2)+(g/4)):=wc0 1 (-2) _ rfl
  have f45:(0 <= (-(g/8))\/0 <= (-1)+(g/8)):=wdz _
  have f46:(0 <= 1+(-(a/2))\/0 <= (-2)+(a/2)):=wc0 1 (-2) _ rfl
  have f47:(0 <= (-(u/2))\/0 <= (-1)+(u/2)):=wdz _
  have f48:(0 <= 2+(-k)\/0 <= (-3)+k):=wc0 2 (-3) _ rfl
  have f49:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=weD _
  have f50:(0 <= 6+(-w)\/0 <= (-7)+w):=wc0 6 (-7) _ rfl
  have f51:(0 <= (-i)\/0 <= (-1)+i):=wdz _
  have f52:(0 <= 3+(-k)\/0 <= (-4)+k):=wc0 3 (-4) _ rfl
  have f53:(0 <= (-(u/4))\/0 <= (-1)+(u/4)):=wdz _
  have f54:(0 <= (-2)+(-((e-u)/4))\/0 <= 1+((e-u)/4)):=wc0 (-2) 1 _ rfl
  have f55:(0 <= (-2)+(-(a/2))+(2)*(u/4)+(-g)+r\/0 <= 1+(a/2)+(-2)*(u/4)+g+(-r)):=by clear*-;omega
  have f56:(0 <= (-1)+(-((e-u)/4))+(-(u/4))\/0 <= ((e-u)/4)+(u/4)):=by clear*-;omega
  have f57:(0 <= 2+(-(g/4))\/0 <= (-3)+(g/4)):=wc0 2 (-3) _ rfl
  have f58:(0 <= 3+(-(u/4))\/0 <= (-4)+(u/4)):=wc0 3 (-4) _ rfl
  have f59:(0 <= 15+(-w)\/0 <= (-16)+w):=wc0 15 (-16) _ rfl
  have f60:(0 <= 16+(-w)\/0 <= (-17)+w):=wc0 16 (-17) _ rfl
  have f61:(0 <= 12+(-g)\/0 <= (-13)+g):=wc0 12 (-13) _ rfl
  have f62:(0 <= 1+(-(g/8))\/0 <= (-2)+(g/8)):=wc0 1 (-2) _ rfl
  have f63:(0 <= 4+(-k)\/0 <= (-5)+k):=wc0 4 (-5) _ rfl
  have f64:(0 <= 2+(-(u/2))\/0 <= (-3)+(u/2)):=wc0 2 (-3) _ rfl
  have f65:(0 <= (-1)+(-D)\/0 <= D):=weD _
  have f66:(0 <= 6+(-u)\/0 <= (-7)+u):=wc0 6 (-7) _ rfl
  have f67:(0 <= (-v)\/0 <= (-1)+v):=wdz _
  have f68:(0 <= (-a)\/0 <= (-1)+a):=wdz _
  have f69:(0 <= 3+(-((r-e)/2))\/0 <= (-4)+((r-e)/2)):=wc0 3 (-4) _ rfl
  exact qRk (pZB 11 (pZB 5 (pZB 2 (pZB 1 (pZL (a/2)) (pZL D)) (pZB 3 (pZL (g/4)) (pZB 4 (pZL M) (pZL (g/8))))) (pZB 8 (pZB 6 (pZL ((r-e)/2)) (pZB 7 (pZL ((e-u)/4)) (pZL (u/4)))) (pZB 9 (pZL (u/2)) (pZB 10 (pZL a) (pZL b))))) (pZB 16 (pZB 13 (pZB 12 (pZL e) (pZL g)) (pZB 14 (pZL ht) (pZB 15 (pZL i) (pZL k)))) (pZB 19 (pZB 17 (pZL r) (pZB 18 (pZL tw) (pZL u))) (pZB 20 (pZL v) (pZB 21 (pZL w) (pZL z)))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,f27⟩,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f35,f36⟩,⟨f37,f38⟩⟩,⟨⟨f39,f40⟩,⟨f41,f42⟩⟩⟩,⟨⟨⟨f43,f44⟩,⟨f45,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,⟨f50,f51⟩⟩⟩⟩⟩,⟨⟨⟨⟨f52,f53⟩,⟨f54,f55⟩⟩,⟨⟨f56,f57⟩,⟨f58,⟨f59,f60⟩⟩⟩⟩,⟨⟨⟨f61,f62⟩,⟨f63,f64⟩⟩,⟨⟨f65,f66⟩,⟨f67,⟨f68,f69⟩⟩⟩⟩⟩⟩⟩
end ProximityPrize.SubmissionBinaryLower.T60
end
section
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev wlQ:_F:=(_p (_s (_s (_n 1) _v3) _v6))
private abbrev wlV:_F:=(_p (_s (_a (_s (_s (_m 2 _v5) _v4) (_m 4 _v6)) (_m 3 _v3)) _v8))
private abbrev wqy:_F:=(_p (_s (_n 1) _v2))
private abbrev ws6:_F:=(_p (_a _v0 (_m 8 _v7)))
private abbrev wte:_F:=(_p (_a (_s (_s _v4 (_m 2 _v0)) _v9) _v1))
private abbrev wsZ:_F:=(_p (_g (_a (_s (_s _v4 (_m 2 _v0)) _v9) _v1)))
private abbrev wti:_F:=(_p (_s (_s (_a (_m 2 _v1) _v3) (_m 4 _v6)) _v4))
private abbrev wsY:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v0) (_m 4 _v1)) (_m 2 _v2)) (_m 5 _v3)) (_n 2)) (_m 5 _v4)))
private abbrev wtb:_F:=(_al (_p (_a _v0 (_m 24 _v7))) (_al (_bo (_p (_a (_m 8 _v7) _v0)) (_bo (_p (_s (_m (-8) _v7) _v0)) (_p (_s (_s _v0 (_m 3 _v10)) (_n 1))))) (_bo (_p (_a (_m 16 _v7) _v0)) (_bo (_p (_s (_m (-16) _v7) _v0)) (_p (_s (_s _v0 (_m 3 _v10)) (_n 1)))))))
private abbrev ws4:_F:=(_al (_p (_a _v0 (_m 24 _v7))) (_al (_p (_s (_a (_m 8 _v7) _v0) (_n 1))) (_al (_p (_s (_s (_m (-8) _v7) _v0) (_n 1))) (_al (_p (_s (_m 9 _v0) (_m 8 (_a (_s _v5 _v1) _v4)))) (_p (_s (_m 8 (_a (_s _v5 _v1) _v4)) (_m 11 _v0)))))))
private abbrev wq3:_F:=(_p (_s (_s _v1 _v2) (_m 2 _v11)))
private abbrev wqY:_F:=(_p (_g (_s (_s _v1 _v2) (_m 2 _v11))))
private abbrev wsO:_F:=(_al (_p (_s (_s (_a (_s (_s (_m 3 _v1) (_m 2 _v0)) _v9) (_m 2 _v3)) (_m 3 _v6)) (_n 1))) (_p (_s (_m 3 _v10) _v0)))
private abbrev zbU:_F:=(_al (_p (_g _v6)) (_bo (_p (_s _v9 (_n 1))) (_p (_s (_n 1) _v9))))
private abbrev zc6:_F:=(_p (_a _v5 _v3))
private abbrev zhL:_F:=(_p (_a (_a (_a (_s _v12 (_m 8 _v5)) (_m 4 _v4)) (_n 34)) (_m 31 _v3)))
private abbrev zgF:_F:=(_p (_s _v0 (_n 128)))
private abbrev znZ:_F:=(_p (_s (_a _v5 _v3) (_m 3 _v6)))
private abbrev zmB:_F:=(_p (_s (_s (_s (_a (_m 3 _v5) (_m 3 _v3)) _v1) (_m 4 _v6)) _v8))
private abbrev zwD:_F:=(_p (_s (_s (_a (_a _v7 _v1) (_m 2 _v3)) _v0) _v2))
private abbrev zI1:_F:=(_al (_p (_g _v3)) (_p (_g _v2)))
private abbrev zJK:_F:=(_al (_p (_g _v6)) (_p (_g _v2)))
private abbrev zKJ:_F:=(_al (_p (_a (_s (_a _v7 _v5) _v1) _v4)) (_p (_s (_a (_s _v7 _v5) _v1) _v4)))
private abbrev zJs:_F:=(_p (_s (_a (_a _v4 (_m 2 _v5)) (_m 3 _v3)) (_m 3 _v6)))
private abbrev zIj:_F:=(_al (_p (_s (_a (_a _v7 _v1) (_m 2 _v3)) _v2)) (_p (_a (_a _v7 _v5) _v3)))
private abbrev zKH:_F:=(_p (_s (_a (_a _v5 _v4) _v3) _v6))
private abbrev zK5:_F:=(_al (_p (_g _v6)) (_p (_s _v1 (_n 2))))
private abbrev zH5:_F:=(_al (_p (_g _v2)) (_al (_p (_s _v1 (_n 3))) (_p (_s (_n 1) _v1))))
private abbrev zK0:_F:=(_al (_p (_s _v1 (_n 1))) (_p (_g _v2)))
private abbrev zHP:_F:=(_al (_p (_s _v7 _v0)) (_p (_s _v1 (_n 15))))
private abbrev zKm:_F:=(_p (_a (_s (_a _v1 _v3) _v0) _v7))
private abbrev zIr:_F:=(_p (_s (_a (_s _v5 _v1) _v4) (_m 16 _v13)))
private abbrev zKZ:_F:=(_p (_g (_s (_a (_s _v5 _v1) _v4) (_m 16 _v13))))
private abbrev zLs:_F:=(_p (_s (_a (_n 1) (_m 2 _v14)) _v9))
private abbrev qkr:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 11 _v5) (_m 11 _v1)) (_m (-19) _v2)) (_m (-2) _v4)) (_m (-11) _v0)) (_m 25 _v3)) (_m (-30) _v6)) (_m 11 _v7))))
private abbrev qnN:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 11 _v5) (_m 11 _v1)) (_m (-22) _v2)) (_m (-2) _v4)) (_m (-11) _v0)) (_m 23 _v3)) (_m (-28) _v6)) (_m 11 _v7))))
private abbrev qlh:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 152 _v5) (_m 152 _v1)) (_m (-304) _v2)) (_m (-28) _v4)) (_m (-152) _v0)) (_m 390 _v3)) (_m (-368) _v6)) (_m 152 _v7))))
private abbrev qjV:_F:=(_al (_p (_g _v6)) (_bo (_p (_s _v1 (_n 2))) (_p (_g _v4))))
private abbrev qfT:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 57 _v5) (_m 57 _v1)) (_m (-15) _v2)) (_m (-11) _v4)) (_m (-57) _v0)) (_m 129 _v3)) (_m (-138) _v6)) (_m 57 _v7))))
private abbrev qg6:_F:=(_al (_p (_a (_s _v7 _v0) _v1)) (_al (_p (_g _v3)) (_p (_s _v1 (_n 3)))))
private abbrev qlJ:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 19 _v5) (_m 21 _v1)) (_m 6 _v2)) (_m (-3) _v4)) (_m (-21) _v0)) (_m 38 _v3)) (_m (-49) _v6)) (_m 21 _v7)) (_m 1 _v12))))
section ProofsTLongDeep69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUG (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w):
  0<=16*k+16*r-32*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low:i=0-> r=1-> w<=0:=by
  intro i0 r0
  clear*-i0 r0 wi sharp te so bn vn
  omega
 clear*-ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0/\v=0\/e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1<;>omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0<;>omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCUH (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w):
  0<=16*k+16*r+6*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-512:=by clear*-gp ge;omega
 have h20:0 <= r-g:=by omega
 have h21:0 <= w+r-2*g\/0 <= r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <= -1-((16)*k+(16)*r+(6)*e+(-3)*w+(-16)*g+(32)*i+(-45)*v+(16)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem uCUI (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w):
  0<=16*k+16*r+6*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h22:0 <= r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24:0 <= r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25:0 <= k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34:0 <= d-g\/0 <= r-15:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36:0 <= 3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad:0 <= -1-((16)*k+(16)*r+(6)*e+(-3)*w+(-16)*g+(32)*i+(-45)*v+(16)*d):=by clear*-bad65;omega
 obtain h34|h34:=h34
 ·linarith only[bad,h2,h22,h24,h25,h34,h36,h5,h9]
 ·linarith only[bad,h0,h2,h22,h34,h36,h4,h5,h9]
private theorem uCUJ (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w):
  0<=16*k+16*r+6*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-512:=by clear*-gp ge;omega
 have h20:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by omega
 have h21:0 <= 2*r+i-4*v-w:=by omega
 have h22:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h25:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by clear*-bl pd;omega
 have h26:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by clear*-bl pd;omega
 have h31:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= 3*(g/3)-g:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right
  clear*-ze wm ie
  omega
 by_contra! bad65
 have bad:0 <= -1-((16)*k+(16)*r+(6)*e+(-3)*w+(-16)*g+(32)*i+(-45)*v+(16)*d):=by clear*-bad65;omega
 exact _go 17 (_B 5 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_B 4 (_L i) (_L w)))) (_B 8 (_B 6 (_L k) (_B 7 (_L v) (_L d))) (_B 9 (_L b) (_B 10 (_L a) (_L (g/3)))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 16 _v5) (_m 16 _v1)) (_m 6 _v2)) (_m (-3) _v4)) (_m (-16) _v0)) (_m 32 _v3)) (_m (-45) _v6)) (_m 16 _v7))))) (_L (_p _v3))) (_B 3 (_L (_p _v9)) (_L ws6))) (_B 6 (_B 5 (_L (_p (_s _v0 (_n 512)))) (_L (_p _v8))) (_B 7 (_L wte) (_B 8 (_L wsZ) (_L wti))))) (_B 13 (_B 11 (_B 10 (_L wsY) (_L wtb)) (_B 12 (_L ws4) (_L wsO))) (_B 15 (_B 14 (_L wlQ) (_L (_p _v2))) (_B 16 (_L wlV) (_B 17 (_L _0) (_L _0)))))) (_J 10 (_V 11 0x1200a3f883860281425d420050828601200a146010050828292012400) (_J 10 (_J 12 (_J 11 (_V 3 0x10b03100204) (_J 11 (_Z 16 11) (_J 11 (_Z 3 11) (_J 11 (_V 11 0xcc0f780e540d0b0be806cc0505042803e80270011400) (_V 9 0x80e0b0c020b010903080b07020302010100))))) (_Z 17 12)) (_V 11 0x1200a3f883890281425d420050828601200a143010050828292012400))) 16 ⟨⟨⟨⟨bad,h0⟩,⟨h10,h16⟩⟩,⟨⟨h18,h2⟩,⟨h20.1,⟨h20.2,h21⟩⟩⟩⟩,⟨⟨⟨h22,h25⟩,⟨h26,h31⟩⟩,⟨⟨h4,h5⟩,⟨h9,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCGx (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=6):
  0<=16*k+16*r-32*e-3*w-16*g+32*i-45*v+16*((2:ℤ)^l*D)+38*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-64<=(2:ℤ)^l*D:=by rw[mid];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact uCUG st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUH st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 ·have pay:=uCUI st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUJ st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUe (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w):
  0<=461*k+461*r-922*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low:i=0-> r=1-> w<=0:=by
  intro i0 r0
  clear*-i0 r0 wi sharp te so bn vn
  omega
 clear*-ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0/\v=0\/e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1<;>omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0<;>omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCUf (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w):
  0<=461*k+461*r-263*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-512:=by clear*-gp ge;omega
 have h20:0 <= r-g:=by omega
 have h21:0 <= w+r-2*g\/0 <= r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <= -1-((461)*k+(461)*r+(-263)*e+(-87)*w+(-461)*g+(1185)*i+(-1207)*v+(461)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private theorem uCUg (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w):
  0<=461*k+461*r-263*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h22:0 <= r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23:0 <= d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24:0 <= r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25:0 <= k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34:0 <= d-g\/0 <= r-15:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36:0 <= 3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad:0 <= -1-((461)*k+(461)*r+(-263)*e+(-87)*w+(-461)*g+(1185)*i+(-1207)*v+(461)*d):=by clear*-bad65;omega
 obtain h34|h34:=h34
 ·linarith only[bad,h2,h22,h23,h24,h25,h34,h8,h9]
 ·linarith only[bad,h0,h2,h23,h34,h36,h4,h5,h9]
private theorem uCUh (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w):
  0<=461*k+461*r-263*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= d+64:=by clear*-db;omega
 have h18:0 <= g-512:=by clear*-gp ge;omega
 have h20:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by omega
 have h21:0 <= 2*r+i-4*v-w:=by omega
 have h22:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0 <= -v\/0 <= a-1/\0 <= 1-a:=by omega
 have h25:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by clear*-bl pd;omega
 have h26:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by clear*-bl pd;omega
 have h31:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= 3*(g/3)-g:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right
  clear*-ze wm ie
  omega
 by_contra! bad65
 have bad:0 <= -1-((461)*k+(461)*r+(-263)*e+(-87)*w+(-461)*g+(1185)*i+(-1207)*v+(461)*d):=by clear*-bad65;omega
 exact _go 25 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 10 (_L a) (_B 11 (_L (g/3)) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 461 _v5) (_m 461 _v1)) (_m (-263) _v2)) (_m (-87) _v4)) (_m (-461) _v0)) (_m 1185 _v3)) (_m (-1207) _v6)) (_m 461 _v7))))) (_B 2 (_L (_p _v3)) (_L (_p _v9)))) (_B 5 (_B 4 (_L wq3) (_L wqY)) (_B 6 (_L ws6) (_L (_p (_a _v7 (_n 64))))))) (_B 10 (_B 8 (_L (_p (_s _v0 (_n 512)))) (_B 9 (_L (_p _v8)) (_L wte))) (_B 12 (_B 11 (_L wsZ) (_L wti)) (_B 13 (_L wsY) (_L zbU))))) (_B 21 (_B 17 (_B 15 (_L wtb) (_B 16 (_L ws4) (_L (_p _v6)))) (_B 19 (_B 18 (_L wsO) (_L wlQ)) (_B 20 (_L wqy) (_L wlV)))) (_B 24 (_B 22 (_L _0) (_B 23 (_L _0) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 14 (_V 11 0x40d40a510df029305670a380cf828c140a0a2d327028940d40a2014c42874c9c0a099a302814800) (_J 14 (_J 17 (_J 15 (_V 3 0x10f03150207) (_J 15 (_Z 21 15) (_J 15 (_Z 5 15) (_J 15 (_V 11 0x24c029408380a4fe049fc3c29c028909300a20d01c07342850a700a0829c02810800) (_C 1 341 (_V 10 0x267029708380a4c4a1029111d40a40073428f11200a28198828701cd0a1405902820800) (_C 11 170 (_V 4 0x218011701130104) (_C 9 1 (_V 10 0x36a029931500a6096e029105670a3c2c6c29533600a2a104028618a80a0c8ea02811800) (_C 1 342 (_V 11 0x11d40a68059029910700a604a1029111d40a40073428f11200a28198828701cd0a1420e02830800) (_J 13 (_V 9 0x4b900a681b6029309010a3ca5f4295bc980a34448028c0193f00e198e202812800) (_Z 27 25)))))))))) (_Z 22 17)) (_V 11 0x81a80a521be029310350a3819f028c28140a2e64e028981a80a2013ec28799380a0b34602819000))) 21 ⟨⟨⟨⟨bad,⟨h0,h10⟩⟩,⟨⟨h11.1,h11.2⟩,⟨h16,h17⟩⟩⟩,⟨⟨h18,⟨h2,h20.1⟩⟩,⟨⟨h20.2,h21⟩,⟨h22,h23⟩⟩⟩⟩,⟨⟨⟨h25,⟨h26,h3⟩⟩,⟨⟨h31,h4⟩,⟨h6,h9⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCGy (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=6):
  0<=461*k+461*r-922*e-87*w-461*g+1185*i-1207*v+461*((2:ℤ)^l*D)+659*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-64<=(2:ℤ)^l*D:=by rw[mid];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact uCUe st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUf st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 ·have pay:=uCUg st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUh st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCU6 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=23*k+30*r-53*e-2*w-30*g+64*i-43*v+30*d+1*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h15:0 <= k-r+w-64*((k-r+w)/64)/\0 <= -(k-r+w-64*((k-r+w)/64)):=by clear*-pt;omega
 have h16:0 <= d+64:=by clear*-db;omega
 have h17:0 <= -i\/0 <= -e:=by clear*-ne ii iv vn;omega
 have h19:0 <= -v\/0 <= -e:=by clear*-ne ii iv vn;omega
 have h20:0 <= g/\0 <= -(g):=by clear*-g0;omega
 have h21:0 <= r+i-w:=by clear*-wi;omega
 have h25:0 <= d+k-r+w\/0 <= d-k+r-w:=by clear*-zl;omega
 have h26:0 <= w+2*k+3*i-e:=by clear*-ii te er eu zero k0;omega
 have h27:0 <= w+2*k+3*i-3*v:=by clear*-ii vn iv z3 zero k0 so bn;omega
 have h28:0 <= r-e:=by clear*-er eu en rn;omega
 have h29:0 <= r-2*v:=by clear*-iv ii vn z3 rn;omega
 have h30:0 <= d+r+2*i-e\/0 <= d+k+i:=by clear*-zl wi zero ii te er eu k0;omega
 have h32:0 <= k+w+i-v:=by clear*-ii k0 zero z3 so bn vn iv;omega
 have h34:0 <= cash:=by clear*-pos floor;omega
 have h35:0 <= cash-8*k+4*w+34+31*i:=by clear*-pos floor;omega
 by_contra! bad65
 have bad:0 <= -1-((23)*k+(30)*r+(-53)*e+(-2)*w+(-30)*g+(64)*i+(-43)*v+(30)*d+(1)*cash):=by clear*-bad65;omega
 exact _go 18 (_B 8 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_L d)))) (_B 12 (_B 10 (_B 9 (_L b) (_L (0:ℤ))) (_B 11 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L cash) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_B 16 (_L (0:ℤ)) (_L ((k-r+w)/64))))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 23 _v5) (_m 30 _v1)) (_m (-53) _v2)) (_m (-2) _v4)) (_m (-30) _v0)) (_m 64 _v3)) (_m (-43) _v6)) (_m 30 _v7)) (_m 1 _v12))))) (_B 2 (_L (_p _v3)) (_L (_p (_s (_a (_s _v5 _v1) _v4) (_m 64 _v16)))))) (_B 5 (_B 4 (_L (_p (_g (_s (_a (_s _v5 _v1) _v4) (_m 64 _v16))))) (_L (_p (_a _v7 (_n 64))))) (_B 6 (_L zI1) (_L zJK)))) (_B 10 (_B 8 (_L (_p _v8)) (_B 9 (_L (_p _v0)) (_L (_p (_g _v0))))) (_B 12 (_B 11 (_L (_p (_s (_a _v1 _v3) _v4))) (_L zKJ)) (_B 13 (_L (_p (_s (_a (_a _v4 (_m 2 _v5)) (_m 3 _v3)) _v2))) (_L zJs))))) (_B 21 (_B 17 (_B 15 (_L (_p (_s _v1 _v2))) (_B 16 (_L (_p (_s _v1 (_m 2 _v6)))) (_L (_p _v6)))) (_B 19 (_B 18 (_L zIj) (_L zKH)) (_B 20 (_L (_p _v12)) (_L zhL)))) (_B 25 (_B 23 (_B 22 (_L wlQ) (_L wqy)) (_B 24 (_L zc6) (_L wlV))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_J 11 (_J 6 (_C 5 63 (_J 5 (_C 16 0 (_C 4 0 (_V 10 0x646c070029a0113350e1e0b1e092b06070340010100) (_V 12 0x1b46c780029a35186a1602137e103c0b3c0935071f0578030200)) (_V 5 0x401a0119010a01050102)) (_C 16 0 (_V 11 0xe0029a02132b0f0d0e3c0b320a3c095d050e034e010200) (_V 11 0x801a08150214270f090e3c0b4a0a3c09610502020200))) (_V 10 0x4191d160114180e1b0b210a1e092b0603040100)) (_C 16 0 (_V 11 0xe0029902132b0f0d0e3c0b320a3c095d060e034e010200) (_V 11 0x801908150214270f090e3c0b4a0a3c09610602020200))) (_J 6 (_J 5 (_C 2 0 (_V 9 0x7c1903130912280d230c5a0b5a092a050300) (_C 5 2 (_C 5 0 (_V 7 0x41b011901180410010c01070605) (_J 17 (_V 9 0x191b191601131c11020b1e092b0608010100) (_C 16 (-1) (_V 11 0x10e0029c151a01dd0a5808501c4fd0480438291010e0a263c1804382830900) (_V 11 0x1c0029c191b191601131c0e1e0b1e092b061c0240010100)))) (_V 9 0x251a3516011418121e0b1e09130609010100))) (_V 9 0x2a17031333121a0d070c5a0b5a0998050300)) (_V 9 0x2a17031333121a0d070c5a0b5a0998060300))) 25 ⟨⟨⟨⟨bad,⟨h0,h15.1⟩⟩,⟨⟨h15.2,h16⟩,⟨h17,h19⟩⟩⟩,⟨⟨h2,⟨h20.1,h20.2⟩⟩,⟨⟨h21,h25⟩,⟨h26,h27⟩⟩⟩⟩,⟨⟨⟨h28,⟨h29,h3⟩⟩,⟨⟨h30,h32⟩,⟨h34,h35⟩⟩⟩,⟨⟨⟨h4,h6⟩,⟨h8,h9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCU7 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=23*k+30*r+24*e-2*w-30*g+64*i-43*v+30*d+1*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-512:=by clear*-gp ge;omega
 have h20:0 <= r-g:=by omega
 have h21:0 <= w+r-2*g\/0 <= r+i-2*g:=by omega
 have h25:0 <= cash:=by clear*-pos floor;omega
 have h26:0 <= cash-8*k+4*w+34+31*i:=by clear*-pos floor;omega
 by_contra! bad65
 have bad:0 <= -1-((23)*k+(30)*r+(24)*e+(-2)*w+(-30)*g+(64)*i+(-43)*v+(30)*d+(1)*cash):=by clear*-bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h16,h18,h2,h20,h21,h25,h26,h3,h5,h9]
 ·linarith only[bad,h16,h18,h2,h21,h25,h26,h4,h5,h8,h9]
private theorem uCU8 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=23*k+30*r+24*e-2*w-30*g+64*i-43*v+30*d+1*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:0 <= b:=by clear*-bn;omega
 have h5:0 <= e:=by clear*-en;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h22:0 <= r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23:0 <= d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24:0 <= r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36:0 <= 3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h37:0 <= cash:=by clear*-pos floor;omega
 by_contra! bad65
 have bad:0 <= -1-((23)*k+(30)*r+(24)*e+(-2)*w+(-30)*g+(64)*i+(-43)*v+(30)*d+(1)*cash):=by clear*-bad65;omega
 linarith only[bad,h2,h22,h23,h24,h36,h37,h5,h8,h9]
private theorem uCU9 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-64<=d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=23*k+30*r+24*e-2*w-30*g+64*i-43*v+30*d+1*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-512:=by clear*-gp ge;omega
 have h20:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by omega
 have h21:0 <= 2*r+i-4*v-w:=by omega
 have h22:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h25:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by clear*-bl pd;omega
 have h26:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by clear*-bl pd;omega
 have h34:0 <= cash:=by clear*-pos floor;omega
 have h35:0 <= cash-8*k+4*w+34+31*i:=by clear*-pos floor;omega
 by_contra! bad65
 have bad:0 <= -1-((23)*k+(30)*r+(24)*e+(-2)*w+(-30)*g+(64)*i+(-43)*v+(30)*d+(1)*cash):=by clear*-bad65;omega
 exact _go 24 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 11 (_B 10 (_L a) (_L (g/3))) (_B 12 (_L (0:ℤ)) (_L cash))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 23 _v5) (_m 30 _v1)) (_m 24 _v2)) (_m (-2) _v4)) (_m (-30) _v0)) (_m 64 _v3)) (_m (-43) _v6)) (_m 30 _v7)) (_m 1 _v12))))) (_L (_p _v9))) (_B 3 (_L ws6) (_L (_p (_s _v0 (_n 512)))))) (_B 6 (_B 5 (_L (_p _v8)) (_L wte)) (_B 7 (_L wsZ) (_B 8 (_L wti) (_L wsY))))) (_B 14 (_B 11 (_B 10 (_L wtb) (_L ws4)) (_B 12 (_L (_p _v6)) (_B 13 (_L (_p _v12)) (_L zhL)))) (_B 16 (_B 15 (_L wlQ) (_L (_p _v2))) (_B 17 (_L wlV) (_B 18 (_L _0) (_L _0)))))) (_J 9 (_V 12 0x4fba0a42b2b028f028c0a340e0028c3ae40a2c1e3c2890dc60a21f9402854fba0a1022442837e500a041830280) (_J 9 (_J 10 (_V 3 0x10a03110203) (_J 10 (_Z 17 10) (_J 10 (_Z 2 10) (_J 10 (_V 12 0x2b00a400f0028f100d180c04080a2ca4280da028502b00a10640e58080da02812800) (_V 10 0xaa028f600e180d06280a2d7428d02009d028705035a021800))))) (_V 12 0x9f740a4005656038f05180a341c0028c75c80a2c5ab42891b8c0a23f2802859f740a10264c283fca00a043060280))) 17 ⟨⟨⟨⟨bad,h10⟩,⟨h16,h18⟩⟩,⟨⟨h2,h20.1⟩,⟨h20.2,⟨h21,h22⟩⟩⟩⟩,⟨⟨⟨h25,h26⟩,⟨h3,⟨h34,h35⟩⟩⟩,⟨⟨h4,h5⟩,⟨h9,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCGz (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=6) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=23*k+30*r-53*e-2*w-30*g+64*i-43*v+30*((2:ℤ)^l*D)+77*(if 0<g then e else 0)+1*cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-64<=(2:ℤ)^l*D:=by rw[mid];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact uCU6 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt pos floor
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCU7 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt pos floor
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 ·have pay:=uCU8 st an dv16 te par dp ge ve kn vr lg db gp pd pt pos floor
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCU9 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt pos floor
 rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongDeep69
section ProofsTLongBroad69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUC (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low:i=0-> r=1-> w<=0:=by
  intro i0 r0
  clear*-i0 r0 wi sharp te so bn vn
  omega
 clear*-ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0/\v=0\/e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1<;>omega
  ·omega
 ·by_cases h:w<0
  ·have ep:e<=k+w:=by
    have nonneg:=zero h
    by_cases h0:k+w=0<;>omega
   rcases ne with ⟨ii0,vv0⟩|e0<;>omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCUD (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= g-128:=by omega
 have h19:0 <= r-g:=by omega
 have h20:0 <= w+r-2*g\/0 <= r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <= -1-((11)*k+(11)*r+(-19)*e+(-2)*w+(-11)*g+(25)*i+(-30)*v+(11)*d):=by clear*-bad65;omega
 obtain h20|h20:=h20
 ·linarith only[bad,h0,h16,h17,h19,h2,h20,h4,h6,h9]
 ·linarith only[bad,h0,h16,h17,h2,h20,h4,h6,h8,h9]
private theorem uCUE (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h19:0 <= k-r+w/\0 <= -(k-r+w):=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h20:0 <= -v\/0 <= r-2:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h22:0 <= d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23:0 <= r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24:0 <= k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h27:0 <= -e\/0 <= r-3\/0 <= 1-r:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h29:0 <= r-1\/0 <= -e:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h33:0 <= d-g\/0 <= r-15:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h35:0 <= 3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad:0 <= -1-((11)*k+(11)*r+(-19)*e+(-2)*w+(-11)*g+(25)*i+(-30)*v+(11)*d):=by clear*-bad65;omega
 exact _go 12 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L qkr) (_L (_p _v3))) (_B 3 (_L (_p (_a (_s _v5 _v1) _v4))) (_B 4 (_L (_p (_g (_a (_s _v5 _v1) _v4)))) (_L (_p _v8))))) (_B 7 (_B 6 (_L zK5) (_L zwD)) (_B 8 (_L (_p (_s _v1 (_m 3 _v6)))) (_B 9 (_L znZ) (_L zH5))))) (_B 15 (_B 12 (_B 11 (_L zK0) (_L (_p _v6))) (_B 13 (_L zHP) (_B 14 (_L zmB) (_L wlQ)))) (_B 17 (_B 16 (_L wqy) (_L zc6)) (_B 18 (_L wlV) (_B 19 (_L _0) (_L _0)))))) (_J 12 (_J 10 (_C 3 0 (_J 9 (_V 9 0x911370c360a5f092608090401033c010500) (_J 9 (_V 9 0x9115f0f370c36092608090401033c010500) (_J 5 (_C 5 0 (_V 6 0x3130312010d040b010a0104) (_V 8 0xd13080f02090b061e05020303010100)) (_Z 5 9)))) (_V 9 0x4a120611390f260e070d210c280a0d040300)) (_V 9 0x2110410010d050c0d0a0607060603040100)) (_V 9 0x611180f260e070d070c21060d0408010300)) 18 ⟨⟨⟨⟨bad,h0⟩,⟨h19.1,⟨h19.2,h2⟩⟩⟩,⟨⟨h20,h22⟩,⟨h23,⟨h24,h27⟩⟩⟩⟩,⟨⟨⟨h29,h3⟩,⟨h33,⟨h35,h4⟩⟩⟩,⟨⟨h6,h8⟩,⟨h9,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCUF (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= g-128:=by omega
 have h19:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by omega
 have h20:0 <= 2*r+i-4*v-w:=by omega
 have h21:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h24:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by clear*-bl pd;omega
 have h25:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by clear*-bl pd;omega
 have h30:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= 3*(g/3)-g:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right
  clear*-ze wm ie
  omega
 by_contra! bad65
 have bad:0 <= -1-((11)*k+(11)*r+(-19)*e+(-2)*w+(-11)*g+(25)*i+(-30)*v+(11)*d):=by clear*-bad65;omega
 exact _go 15 (_B 5 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_B 4 (_L i) (_L w)))) (_B 8 (_B 6 (_L k) (_B 7 (_L v) (_L d))) (_B 9 (_L b) (_B 10 (_L a) (_L (g/3)))))) (_B 9 (_B 4 (_B 2 (_B 1 (_L qkr) (_L (_p _v3))) (_B 3 (_L (_p _v9)) (_L ws6))) (_B 6 (_B 5 (_L zgF) (_L wte)) (_B 7 (_L wsZ) (_B 8 (_L (_p _v8)) (_L wti))))) (_B 13 (_B 11 (_B 10 (_L wsY) (_L wtb)) (_B 12 (_L ws4) (_L wsO))) (_B 15 (_B 14 (_L wlQ) (_L wqy)) (_B 16 (_L wlV) (_B 17 (_L _0) (_L _0)))))) (_J 12 (_J 11 (_V 11 0x2103c072028e300c0b0b0c08840760050d04900260011800) (_J 11 (_J 10 (_V 11 0x2103c072028e0c0d3c0c0b0a840754050d04900260011800) (_J 10 (_Z 16 11) (_V 11 0x1603c04c028e080d280c0b0a580738050504600240011000))) (_J 11 (_Z 3 11) (_J 11 (_V 11 0x380f980e100d030b3807400502040b03400230010800) (_V 10 0x6a028ed00c210b10091808d0060204210350011800))))) (_J 10 (_V 11 0x2103c070028e0b0a04093008840798050d04980288011800) (_J 10 (_Z 17 12) (_Z 17 12)))) 16 ⟨⟨⟨⟨bad,h0⟩,⟨h10,h16⟩⟩,⟨⟨h17,h19.1⟩,⟨h19.2,⟨h2,h20⟩⟩⟩⟩,⟨⟨⟨h21,h24⟩,⟨h25,h30⟩⟩,⟨⟨h4,h6⟩,⟨h9,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCGu (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:4<=l):
  0<=11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact uCUC st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact uCUD st an dv16 te par dp ge ve gr far fd wf wc gp pd pt
 ·exact uCUE st an dv16 te par dp ge ve kn vr lg gp pd pt
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact uCUF st an dv16 te par dp ge ve wm wv va wp bl gp pd pt
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUa (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low:i=0-> r=1-> w<=0:=by
  intro i0 r0
  clear*-i0 r0 wi sharp te so bn vn
  omega
 clear*-ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0/\v=0\/e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1<;>omega
  ·omega
 ·by_cases h:w<0
  ·have ep:e<=k+w:=by
    have nonneg:=zero h
    by_cases h0:k+w=0<;>omega
   rcases ne with ⟨ii0,vv0⟩|e0<;>omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCUb (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= g-128:=by omega
 have h19:0 <= r-g:=by omega
 have h20:0 <= w+r-2*g\/0 <= r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <= -1-((11)*k+(11)*r+(-22)*e+(-2)*w+(-11)*g+(23)*i+(-28)*v+(11)*d):=by clear*-bad65;omega
 obtain h20|h20:=h20
 ·linarith only[bad,h0,h16,h17,h19,h2,h20,h4,h6,h9]
 ·linarith only[bad,h0,h16,h17,h2,h20,h4,h6,h8,h9]
private theorem uCUc (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h19:0 <= k-r+w/\0 <= -(k-r+w):=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h20:0 <= -v\/0 <= r-2:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h21:0 <= r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h22:0 <= d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23:0 <= r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24:0 <= k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h27:0 <= -e\/0 <= r-3\/0 <= 1-r:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h29:0 <= r-1\/0 <= -e:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h33:0 <= d-g\/0 <= r-15:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h35:0 <= 3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad:0 <= -1-((11)*k+(11)*r+(-22)*e+(-2)*w+(-11)*g+(23)*i+(-28)*v+(11)*d):=by clear*-bad65;omega
 exact _go 12 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L qnN) (_L (_p _v3))) (_B 3 (_L (_p (_a (_s _v5 _v1) _v4))) (_B 4 (_L (_p (_g (_a (_s _v5 _v1) _v4)))) (_L (_p _v8))))) (_B 7 (_B 6 (_L zK5) (_L zKm)) (_B 8 (_L zwD) (_B 9 (_L (_p (_s _v1 (_m 3 _v6)))) (_L znZ))))) (_B 15 (_B 12 (_B 11 (_L zH5) (_L zK0)) (_B 13 (_L (_p _v6)) (_B 14 (_L zHP) (_L zmB)))) (_B 18 (_B 16 (_L wlQ) (_B 17 (_L wqy) (_L zc6))) (_B 19 (_L wlV) (_B 20 (_L _0) (_L _0)))))) (_J 13 (_J 11 (_C 3 0 (_J 10 (_V 9 0xa12010e370d380b6e0a20090b0432010500) (_J 10 (_V 9 0xa126e10010e370d380a20090b0432010500) (_C 5 0 (_V 6 0x3140313010e040c010b0104) (_J 5 (_V 8 0xd140b10020a0b071c05020301010100) (_Z 5 10))))) (_V 9 0x3e1306124210200f070e210d280b0d040300)) (_V 9 0xe122b11020e2a0d770b2c08230710040700)) (_V 9 0x6122510200f070e070d1d0704060d040300)) 19 ⟨⟨⟨⟨bad,h0⟩,⟨h19.1,⟨h19.2,h2⟩⟩⟩,⟨⟨h20,h21⟩,⟨h22,⟨h23,h24⟩⟩⟩⟩,⟨⟨⟨h27,h29⟩,⟨h3,⟨h33,h35⟩⟩⟩,⟨⟨h4,⟨h6,h8⟩⟩,⟨h9,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCUd (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h15:0 <= k-r+w-16*((k-r+w)/16)/\0 <= -(k-r+w-16*((k-r+w)/16)):=by clear*-pt;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= g-128:=by omega
 have h19:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by omega
 have h20:0 <= 2*r+i-4*v-w:=by omega
 have h21:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h24:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by clear*-bl pd;omega
 have h25:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by clear*-bl pd;omega
 have h30:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= 3*(g/3)-g:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right
  clear*-ze wm ie
  omega
 by_contra! bad65
 have bad:0 <= -1-((11)*k+(11)*r+(-22)*e+(-2)*w+(-11)*g+(23)*i+(-28)*v+(11)*d):=by clear*-bad65;omega
 exact _go 19 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 5 (_B 4 (_L i) (_L w)) (_B 6 (_L k) (_L v)))) (_B 10 (_B 8 (_L d) (_B 9 (_L b) (_L a))) (_B 12 (_B 11 (_L (g/3)) (_L ((r-e)/2))) (_B 13 (_L (0:ℤ)) (_L ((k-r+w)/16)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L qnN) (_B 2 (_L (_p _v3)) (_L (_p _v9)))) (_B 4 (_L wq3) (_B 5 (_L wqY) (_L zIr)))) (_B 9 (_B 7 (_L zKZ) (_B 8 (_L ws6) (_L zgF))) (_B 10 (_L wte) (_B 11 (_L wsZ) (_L (_p _v8)))))) (_B 18 (_B 15 (_B 13 (_L wti) (_B 14 (_L wsY) (_L wtb))) (_B 16 (_L ws4) (_B 17 (_L (_p _v6)) (_L wsO)))) (_B 21 (_B 19 (_L wlQ) (_B 20 (_L wqy) (_L wlV))) (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_J 17 (_J 15 (_V 11 0x21050082029330110b0f040d840b68090d08980228011800) (_J 15 (_J 14 (_V 11 0x21050082029330110b0e040d840b68090d08980228011800) (_J 14 (_Z 21 15) (_V 11 0x160500580293281118100b0e580b38090508600218011000))) (_J 15 (_Z 7 15) (_J 15 (_V 10 0x3814b013030f380b400902080b07400210010800) (_C 11 42 (_V 11 0x4015d013501170100b0f180c500a16080b0720040800) (_C 6 0 (_C 5 91 (_V 10 0xa4029704c00a58160029560129f0f01080a350031341c0b002833800) (_C 13 11 (_V 11 0x16002986817e01690156813090f0b0758064803b8010800) (_V 11 0x1000a60554029309f80a44042029001690a3ec03427e028a016b0a1c401560040420280))) (_V 10 0x605807c0293e811210f100de80a0208210708011800))))))) (_J 14 (_V 11 0x2105008002930b0e080d240c840ba0090d08a00250011800) (_J 14 (_Z 22 17) (_Z 22 17)))) 21 ⟨⟨⟨⟨bad,⟨h0,h10⟩⟩,⟨h11.1,⟨h11.2,h15.1⟩⟩⟩,⟨⟨h15.2,⟨h16,h17⟩⟩,⟨h19.1,⟨h19.2,h2⟩⟩⟩⟩,⟨⟨⟨h20,⟨h21,h24⟩⟩,⟨h25,⟨h3,h30⟩⟩⟩,⟨⟨h4,⟨h6,h9⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCGv (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:4<=l):
  0<=11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact uCUa st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact uCUb st an dv16 te par dp ge ve gr far fd wf wc gp pd pt
 ·exact uCUc st an dv16 te par dp ge ve kn vr lg gp pd pt
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact uCUd st an dv16 te par dp ge ve wm wv va wp bl gp pd pt
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCU2 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low:i=0-> r=1-> w<=0:=by
  intro i0 r0
  clear*-i0 r0 wi sharp te so bn vn
  omega
 clear*-ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0/\v=0\/e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1<;>omega
  ·omega
 ·by_cases h:w<0
  ·have ep:e<=k+w:=by
    have nonneg:=zero h
    by_cases h0:k+w=0<;>omega
   rcases ne with ⟨ii0,vv0⟩|e0<;>omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCU3 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= g-128:=by omega
 have h19:0 <= r-g:=by omega
 have h20:0 <= w+r-2*g\/0 <= r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <= -1-((152)*k+(152)*r+(-304)*e+(-28)*w+(-152)*g+(390)*i+(-368)*v+(152)*d):=by clear*-bad65;omega
 obtain h20|h20:=h20
 ·linarith only[bad,h0,h16,h17,h19,h2,h20,h4,h6,h9]
 ·linarith only[bad,h0,h16,h17,h2,h20,h4,h6,h8,h9]
private theorem uCU4 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h19:0 <= k-r+w/\0 <= -(k-r+w):=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h20:0 <= -v\/0 <= r-2:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h22:0 <= d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23:0 <= r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24:0 <= k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h27:0 <= -e\/0 <= r-3\/0 <= 1-r:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h29:0 <= r-1\/0 <= -e:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h33:0 <= d-g\/0 <= r-15:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h35:0 <= 3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad:0 <= -1-((152)*k+(152)*r+(-304)*e+(-28)*w+(-152)*g+(390)*i+(-368)*v+(152)*d):=by clear*-bad65;omega
 exact _go 16 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L qlh) (_L (_p _v3))) (_B 3 (_L (_p (_a (_s _v5 _v1) _v4))) (_B 4 (_L (_p (_g (_a (_s _v5 _v1) _v4)))) (_L (_p _v8))))) (_B 7 (_B 6 (_L zK5) (_L zwD)) (_B 8 (_L (_p (_s _v1 (_m 3 _v6)))) (_B 9 (_L znZ) (_L zH5))))) (_B 15 (_B 12 (_B 11 (_L zK0) (_L (_p _v6))) (_B 13 (_L zHP) (_B 14 (_L zmB) (_L wlQ)))) (_B 17 (_B 16 (_L wqy) (_L zc6)) (_B 18 (_L wlV) (_B 19 (_L _0) (_L _0)))))) (_J 12 (_J 10 (_C 3 0 (_J 9 (_V 9 0x2304480340be028c03180a2817c028901800a22b01010682810500) (_J 9 (_V 9 0x2304417c028f200d02f80a300c6028901800a22b01010682810500) (_C 5 0 (_V 6 0x3130312010d040b010a0104) (_J 5 (_V 8 0x2d04e603c7026601805c02851c0356010100) (_Z 5 9))))) (_V 9 0x1520a48704404c028f800e200d980cb80a3c040100)) (_V 9 0xc41101470a41cc34052428c05710a2806f028702df0a1804dc2840700)) (_V 9 0x1c11980f800e200d200c98063c0422010100)) 18 ⟨⟨⟨⟨bad,h0⟩,⟨h19.1,⟨h19.2,h2⟩⟩⟩,⟨⟨h20,h22⟩,⟨h23,⟨h24,h27⟩⟩⟩⟩,⟨⟨⟨h29,h3⟩,⟨h33,⟨h35,h4⟩⟩⟩,⟨⟨h6,h8⟩,⟨h9,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCU5 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h13:0 <= g-128*(g/128)/\0 <= -(g-128*(g/128)):=by clear*-gp ge;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= g-128:=by omega
 have h19:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by omega
 have h20:0 <= 2*r+i-4*v-w:=by omega
 have h21:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h22:0 <= -v\/0 <= a-1/\0 <= 1-a:=by omega
 have h23:0 <= g-3*(g/3)/\0 <= 2-g+3*(g/3):=by omega
 have h24:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by clear*-bl pd;omega
 have h25:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by clear*-bl pd;omega
 have h30:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= 3*(g/3)-g:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right
  clear*-ze wm ie
  omega
 by_contra! bad65
 have bad:0 <= -1-((152)*k+(152)*r+(-304)*e+(-28)*w+(-152)*g+(390)*i+(-368)*v+(152)*d):=by clear*-bad65;omega
 exact _go 19 (_B 9 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L b))))) (_B 13 (_B 11 (_B 10 (_L a) (_L (g/3))) (_B 12 (_L ((r-e)/2)) (_L (0:ℤ)))) (_B 15 (_B 14 (_L (0:ℤ)) (_L (0:ℤ))) (_B 16 (_L (0:ℤ)) (_B 17 (_L (0:ℤ)) (_L (g/128))))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L qlh) (_B 2 (_L (_p _v3)) (_L (_p _v9)))) (_B 5 (_B 4 (_L wq3) (_L wqY)) (_B 6 (_L (_p (_s _v0 (_m 128 _v17)))) (_L (_p (_g (_s _v0 (_m 128 _v17)))))))) (_B 11 (_B 9 (_B 8 (_L ws6) (_L zgF)) (_B 10 (_L wte) (_L wsZ))) (_B 13 (_B 12 (_L (_p _v8)) (_L wti)) (_B 14 (_L wsY) (_L zbU))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_p (_s _v0 (_m 3 _v10)))) (_L (_p (_a (_s (_n 2) _v0) (_m 3 _v10))))) (_B 18 (_L wtb) (_L ws4))) (_B 21 (_B 20 (_L (_p _v6)) (_L wsO)) (_B 22 (_L wlQ) (_L wqy)))) (_B 27 (_B 25 (_B 24 (_L wlV) (_L _0)) (_B 26 (_L _0) (_L _0))) (_B 29 (_B 28 (_L _0) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 20 (_J 18 (_V 11 0x2ac0a5c2980296c0143912280d02ac0a2c09e02893f0803380a080da82810900) (_J 18 (_J 17 (_V 11 0x2ac0a5c2980296c0143911280d02ac0a2c09e02893f0803380a080da82810900) (_J 17 (_Z 24 18) (_V 11 0x1c80a5c1c80296d014f013391101c80a2c0480289170801f00a0808b02810600))) (_J 18 (_Z 7 18) (_J 18 (_V 11 0x1e40a5c17c029660131a1201e40a2c08a02890f085f0702280a0807c82810500) (_J 14 (_C 11 42 (_V 11 0x328600654296c314d9131312b40a4408130765040f020100) (_C 0 128 (_V 10 0x6a1901400a6120584c4805c028e240d1307a003d2010100) (_C 10 42 (_V 3 0x31a01190110) (_J 17 (_V 10 0x1180a6455e029601f00a50063c292851101bc0a34186028c01f00a0835682811500) (_J 17 (_C 7 (-17) (_C 17 1 (_V 4 0x81d801e01070106) (_V 11 0x1000a780d6029601900a51804ce4487034064028a39070205e6010300)) (_V 4 0x81d031a011c011b)) (_V 10 0x2dc644e4029608a00a500558292ab11e80d08200a2a000816902811200)))))) (_C 11 42 (_V 9 0x1219071605150513050e010d050906080904) (_C 17 1 (_V 12 0x1cc0029a02b80a6408d029601700a50e44ab060087028a3907e606015c0a0c06c82810300) (_V 11 0x40029a03900a580790294015c0a4ce448e060087028a39070205ca010300)))))))) (_J 17 (_V 11 0x2ac0a5c29002963911380d900c02ac0a2c0d602893f0803580a0810282810900) (_J 17 (_Z 25 20) (_Z 25 20)))) 24 ⟨⟨⟨⟨bad,⟨h0,h10⟩⟩,⟨⟨h11.1,h11.2⟩,⟨h13.1,h13.2⟩⟩⟩,⟨⟨⟨h16,h17⟩,⟨h19.1,h19.2⟩⟩,⟨⟨h2,h20⟩,⟨h21,h22⟩⟩⟩⟩,⟨⟨⟨⟨h23.1,h23.2⟩,⟨h24,h25⟩⟩,⟨⟨h3,h30⟩,⟨h4,h6⟩⟩⟩,⟨⟨⟨h9,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCGw (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:4<=l):
  0<=152*k+152*r-304*e-28*w-152*g+390*i-368*v+152*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact uCU2 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact uCU3 st an dv16 te par dp ge ve gr far fd wf wc gp pd pt
 ·exact uCU4 st an dv16 te par dp ge ve kn vr lg gp pd pt
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact uCU5 st an dv16 te par dp ge ve wm wv va wp bl gp pd pt
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongBroad69
section ProofsTLongLow69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUK (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w):
  0<=21*k+21*r-42*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low:i=0-> r=1-> w<=0:=by
  intro i0 r0
  clear*-i0 r0 wi sharp te so bn vn
  omega
 clear*-ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0/\v=0\/e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1<;>omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0<;>omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCUL (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w):
  0<=21*k+21*r+6*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-256:=by clear*-gp ge;omega
 have h20:0 <= r-g:=by omega
 have h21:0 <= w+r-2*g\/0 <= r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <= -1-((21)*k+(21)*r+(6)*e+(-4)*w+(-21)*g+(28)*i+(-58)*v+(21)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem uCUM (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w):
  0<=21*k+21*r+6*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h7:0 <= r:=by clear*-rn;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h22:0 <= r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24:0 <= r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34:0 <= d-g\/0 <= r-15:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36:0 <= 3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad:0 <= -1-((21)*k+(21)*r+(6)*e+(-4)*w+(-21)*g+(28)*i+(-58)*v+(21)*d):=by clear*-bad65;omega
 obtain h34|h34:=h34
 ·linarith only[bad,h2,h22,h24,h34,h36,h5,h7,h9]
 ·linarith only[bad,h0,h2,h22,h34,h36,h4,h5,h9]
private theorem uCUN (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w):
  0<=21*k+21*r+6*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h12:0 <= a-2*(a/2)/\0 <= 1+2*(a/2)-a:=by clear*-an;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= d+32:=by clear*-db;omega
 have h18:0 <= g-256:=by clear*-gp ge;omega
 have h19:0 <= -v\/0 <= e-1:=by omega
 have h20:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by omega
 have h21:0 <= 2*r+i-4*v-w:=by omega
 have h22:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0 <= -v\/0 <= a-1/\0 <= 1-a:=by omega
 have h25:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by clear*-bl pd;omega
 have h26:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by clear*-bl pd;omega
 have h31:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= 3*(g/3)-g:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right
  clear*-ze wm ie
  omega
 by_contra! bad65
 have bad:0 <= -1-((21)*k+(21)*r+(6)*e+(-4)*w+(-21)*g+(28)*i+(-58)*v+(21)*d):=by clear*-bad65;omega
 exact _go 19 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 5 (_B 4 (_L i) (_L w)) (_B 6 (_L k) (_L v)))) (_B 11 (_B 9 (_B 8 (_L d) (_L b)) (_B 10 (_L a) (_L (g/3)))) (_B 13 (_B 12 (_L ((r-e)/2)) (_L (0:ℤ))) (_B 14 (_L (0:ℤ)) (_L (a/2)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 21 _v5) (_m 21 _v1)) (_m 6 _v2)) (_m (-4) _v4)) (_m (-21) _v0)) (_m 28 _v3)) (_m (-58) _v6)) (_m 21 _v7))))) (_L (_p _v3))) (_B 3 (_L (_p _v9)) (_L wq3))) (_B 6 (_B 5 (_L wqY) (_L (_p (_s _v9 (_m 2 _v14))))) (_B 7 (_L zLs) (_L ws6)))) (_B 12 (_B 10 (_B 9 (_L (_p (_a _v7 (_n 32)))) (_L (_p (_s _v0 (_n 256))))) (_B 11 (_L (_al (_p (_g _v6)) (_p (_s _v2 (_n 1))))) (_L (_p _v8)))) (_B 14 (_B 13 (_L wte) (_L wsZ)) (_B 15 (_L wti) (_L wsY))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L zbU) (_L wtb)) (_B 19 (_L ws4) (_L (_p _v6)))) (_B 22 (_B 21 (_L wsO) (_L wlQ)) (_B 23 (_L (_p _v2)) (_L wqy)))) (_B 28 (_B 26 (_B 25 (_L wlV) (_L _0)) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 17 (_V 11 0x3f0632058040029515111c0f200e01480a33f02c4c2405202821800) (_J 17 (_J 20 (_C 1 170 (_V 6 0x31b02150114051302090102) (_J 18 (_V 3 0x11203190209) (_J 18 (_Z 25 18) (_J 18 (_Z 7 18) (_J 18 (_V 11 0x2180a63c05807a029501380a4c7448098028c02180a2c2825a41c09802822800) (_C 11 85 (_C 3 0 (_V 11 0xa61d681cbe146a131512020fbe0d2209150734040800) (_C 4 342 (_V 10 0x320780ac029d601c01800a6c074029515122a09150730040800) (_V 9 0x51e081c0217051505130419010f20080404))) (_C 14 1 (_C 14 0 (_V 12 0x2700a78134029c03580a5806c0294691201350a64040028e02e80a3433c028801380a1809a02832800) (_C 5 181 (_C 3 0 (_V 8 0x2820281f101c18160512080f17090803) (_V 12 0x2b00a80064029d04300a70092029601d00a5454480544299c80d0b300a23201808602830800)) (_J 10 (_V 11 0xfc7c687848586450946430358c28059c2880d0522010300) (_V 12 0x2700a74134029c01b00a51a44804d429901000a380ba028d03580a2833c028801380a1809a02832800)))) (_J 16 (_V 11 0x1b8029d05e00a580a60295bd120db80a40086028f03700a30c022dc1c0dc02854800) (_V 3 0x21d011e0105))))))))) (_Z 26 20)) (_V 11 0x1f80a60064029602000a54fc44e03d00380a4028c01f80a2c44240a402823000))) 25 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h10,h11.1⟩⟩,⟨⟨h11.2,h12.1⟩,⟨h12.2,h16⟩⟩⟩,⟨⟨⟨h17,h18⟩,⟨h19,h2⟩⟩,⟨⟨h20.1,h20.2⟩,⟨h21,h22⟩⟩⟩⟩,⟨⟨⟨⟨h23,h25⟩,⟨h26,h3⟩⟩,⟨⟨h31,h4⟩,⟨h5,h6⟩⟩⟩,⟨⟨⟨h9,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCG0 (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=5):
  0<=21*k+21*r-42*e-4*w-21*g+28*i-58*v+21*((2:ℤ)^l*D)+48*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:256∣g:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:256∣z:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:32∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:32∣k-r+w:=by
  have hu:32∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-32<=(2:ℤ)^l*D:=by rw[mid];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact uCUK st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUL st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 ·have pay:=uCUM st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUN st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUi (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w):
  0<=83*k+83*r-166*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low:i=0-> r=1-> w<=0:=by
  intro i0 r0
  clear*-i0 r0 wi sharp te so bn vn
  omega
 clear*-ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0/\v=0\/e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1<;>omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0<;>omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCUj (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w):
  0<=83*k+83*r+67*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-256:=by clear*-gp ge;omega
 have h20:0 <= r-g:=by omega
 have h21:0 <= w+r-2*g\/0 <= r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <= -1-((83)*k+(83)*r+(67)*e+(-16)*w+(-83)*g+(99)*i+(-202)*v+(83)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem uCUk (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w):
  0<=83*k+83*r+67*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h7:0 <= r:=by clear*-rn;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h22:0 <= r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24:0 <= r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34:0 <= d-g\/0 <= r-15:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36:0 <= 3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad:0 <= -1-((83)*k+(83)*r+(67)*e+(-16)*w+(-83)*g+(99)*i+(-202)*v+(83)*d):=by clear*-bad65;omega
 obtain h34|h34:=h34
 ·linarith only[bad,h2,h24,h34,h36,h5,h7,h9]
 ·linarith only[bad,h2,h22,h3,h34,h36,h4,h5,h9]
private theorem uCUl (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w):
  0<=83*k+83*r+67*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h12:0 <= a-2*(a/2)/\0 <= 1+2*(a/2)-a:=by clear*-an;omega
 have h15:0 <= k-r+w-32*((k-r+w)/32)/\0 <= -(k-r+w-32*((k-r+w)/32)):=by clear*-pt;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= d+32:=by clear*-db;omega
 have h18:0 <= g-256:=by clear*-gp ge;omega
 have h19:0 <= -v\/0 <= e-1:=by omega
 have h20:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by omega
 have h21:0 <= 2*r+i-4*v-w:=by omega
 have h22:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0 <= -v\/0 <= a-1/\0 <= 1-a:=by omega
 have h25:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by clear*-bl pd;omega
 have h26:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by clear*-bl pd;omega
 have h31:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= 3*(g/3)-g:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right
  clear*-ze wm ie
  omega
 by_contra! bad65
 have bad:0 <= -1-((83)*k+(83)*r+(67)*e+(-16)*w+(-83)*g+(99)*i+(-202)*v+(83)*d):=by clear*-bad65;omega
 exact _go 22 (_B 8 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_L d)))) (_B 12 (_B 10 (_B 9 (_L b) (_L a)) (_B 11 (_L (g/3)) (_L ((r-e)/2)))) (_B 14 (_B 13 (_L (0:ℤ)) (_L (0:ℤ))) (_B 15 (_L (a/2)) (_L ((k-r+w)/32)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 83 _v5) (_m 83 _v1)) (_m 67 _v2)) (_m (-16) _v4)) (_m (-83) _v0)) (_m 99 _v3)) (_m (-202) _v6)) (_m 83 _v7))))) (_L (_p _v3))) (_B 3 (_L (_p _v9)) (_L wq3))) (_B 6 (_B 5 (_L wqY) (_L (_p (_s _v9 (_m 2 _v14))))) (_B 7 (_L zLs) (_L (_p (_s (_a (_s _v5 _v1) _v4) (_m 32 _v15))))))) (_B 12 (_B 10 (_B 9 (_L (_p (_g (_s (_a (_s _v5 _v1) _v4) (_m 32 _v15))))) (_L ws6)) (_B 11 (_L (_p (_a _v7 (_n 32)))) (_L (_p (_s _v0 (_n 256)))))) (_B 14 (_B 13 (_L (_al (_p (_g _v6)) (_p (_s _v2 (_n 1))))) (_L (_p _v8))) (_B 15 (_L wte) (_B 16 (_L wsZ) (_L wti)))))) (_B 26 (_B 21 (_B 19 (_B 18 (_L wsY) (_L zbU)) (_B 20 (_L wtb) (_L ws4))) (_B 23 (_B 22 (_L (_p _v6)) (_L wsO)) (_B 24 (_L wlQ) (_B 25 (_L (_p _v2)) (_L wqy))))) (_B 30 (_B 28 (_B 27 (_L wlV) (_L _0)) (_B 29 (_L _0) (_L _0))) (_B 32 (_B 31 (_L _0) (_L _0)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0))))))) (_J 19 (_V 11 0xbac0a6859c029810280a5c1820295f91301cc0a4440a028e0bac0a373c2c40a02824800) (_J 19 (_J 22 (_C 1 170 (_V 6 0x31d021701160515020b0102) (_C 15 11 (_C 11 85 (_J 20 (_V 3 0x114031b020b) (_J 20 (_Z 27 20) (_J 20 (_Z 9 20) (_J 20 (_V 11 0x281f041a14190c171c1501140c0e040d0f0b14040c02) (_C 3 0 (_V 11 0xc602a004300a7c046029d03180a580be0295531403180a3e982d4c2408602840800) (_C 14 0 (_V 12 0x6300a8425a02a004300a7c298029d06500a5d4c5014dc29b03180a3cb14028a03180a1808602840800) (_V 10 0xa21121f0719051705150111050e060b05050904))))))) (_C 5 181 (_J 20 (_V 3 0x114031b020b) (_J 20 (_Z 27 20) (_J 20 (_Z 9 20) (_J 20 (_V 11 0x6a029a02180a60078029702300a545c50078028e01a80a34182d4c2407802820800) (_C 3 0 (_V 8 0x28212820101f181805140811170b0803) (_C 5 180 (_V 9 0x2822101f18182817281505140811170b0803) (_V 11 0x18c8804b42a1861f02000a7a1863285d4c6c0bac28a100843030100))))))) (_J 12 (_V 11 0x6320861f02000a7a18614c6f28300bac28a1008430363010100) (_J 18 (_V 10 0x19f0a800af829f01df0a6c0fc8292101102ce0a30425c28a015f0a0c067c2810500) (_J 20 (_V 3 0x114031b020b) (_J 20 (_Z 27 20) (_J 20 (_Z 9 20) (_J 20 (_V 10 0x8480a8032802976314047b0a6c086029202180a3810c028c29080a284b402811000) (_V 11 0x1a600a7c1840296019f0a501d0c29b06100a840d602900c200a3c5ea028c47100a2834c02832800))))))))) (_V 9 0x1f200a7ba460041829501390a6c404764402b0428af9070300))) (_Z 28 22)) (_V 11 0x7c80a68324029808600a5c4000295f91303980a40218028e07c80a34dc2c21802823000))) 27 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h10,h11.1⟩⟩,⟨⟨h11.2,h12.1⟩,⟨h12.2,h15.1⟩⟩⟩,⟨⟨⟨h15.2,h16⟩,⟨h17,h18⟩⟩,⟨⟨h19,h2⟩,⟨h20.1,⟨h20.2,h21⟩⟩⟩⟩⟩,⟨⟨⟨⟨h22,h23⟩,⟨h25,h26⟩⟩,⟨⟨h3,h31⟩,⟨h4,⟨h5,h6⟩⟩⟩⟩,⟨⟨⟨h9,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCG1 (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=5):
  0<=83*k+83*r-166*e-16*w-83*g+99*i-202*v+83*((2:ℤ)^l*D)+233*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:256∣g:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:256∣z:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:32∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:32∣k-r+w:=by
  have hu:32∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-32<=(2:ℤ)^l*D:=by rw[mid];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact uCUi st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUj st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 ·have pay:=uCUk st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUl st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCVA (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=7*k+32*r-29*e+7*w-32*g+52*i-52*v+32*d+5*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0:0 <= i:=by clear*-ii;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h14:0 <= d-32*(d/32)/\0 <= -(d-32*(d/32)):=by clear*-pd;omega
 have h15:0 <= k-r+w-32*((k-r+w)/32)/\0 <= -(k-r+w-32*((k-r+w)/32)):=by clear*-pt;omega
 have h16:0 <= d+32:=by clear*-db;omega
 have h17:0 <= -i\/0 <= -e:=by clear*-ne ii iv vn;omega
 have h19:0 <= -v\/0 <= -e:=by clear*-ne ii iv vn;omega
 have h20:0 <= g/\0 <= -(g):=by clear*-g0;omega
 have h21:0 <= r+i-w:=by clear*-wi;omega
 have h23:0 <= -v\/0 <= r-2/\0 <= -w:=by clear*-vn ii iv z3;omega
 have h24:0 <= -v\/0 <= w\/0 <= k+w-1:=by clear*-vn ii iv z3;omega
 have h25:0 <= d+k-r+w\/0 <= d-k+r-w:=by clear*-zl;omega
 have h27:0 <= w+2*k+3*i-3*v:=by clear*-ii vn iv z3 zero k0 so bn;omega
 have h28:0 <= r-e:=by clear*-er eu en rn;omega
 have h29:0 <= r-2*v:=by clear*-iv ii vn z3 rn;omega
 have h30:0 <= d+r+2*i-e\/0 <= d+k+i:=by clear*-zl wi zero ii te er eu k0;omega
 have h32:0 <= k+w+i-v:=by clear*-ii k0 zero z3 so bn vn iv;omega
 have h34:0 <= cash:=by clear*-pos floor;omega
 have h35:0 <= cash-8*k+4*w+34+31*i:=by clear*-pos floor;omega
 by_contra! bad65
 have bad:0 <= -1-((7)*k+(32)*r+(-29)*e+(7)*w+(-32)*g+(52)*i+(-52)*v+(32)*d+(5)*cash):=by clear*-bad65;omega
 exact _go 15 (_B 9 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L (0:ℤ)))))) (_B 14 (_B 11 (_B 10 (_L (0:ℤ)) (_L (0:ℤ))) (_B 12 (_L ((r-e)/2)) (_B 13 (_L cash) (_L (0:ℤ))))) (_B 16 (_B 15 (_L (0:ℤ)) (_L ((k-r+w)/32))) (_B 17 (_L (0:ℤ)) (_B 18 (_L (0:ℤ)) (_L (d/32))))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 7 _v5) (_m 32 _v1)) (_m (-29) _v2)) (_m 7 _v4)) (_m (-32) _v0)) (_m 52 _v3)) (_m (-52) _v6)) (_m 32 _v7)) (_m 5 _v12))))) (_L (_p _v3))) (_B 3 (_L wq3) (_L wqY))) (_B 6 (_B 5 (_L (_p (_s _v7 (_m 32 _v18)))) (_L (_p (_g (_s _v7 (_m 32 _v18)))))) (_B 7 (_L (_p (_s (_a (_s _v5 _v1) _v4) (_m 32 _v15)))) (_L (_p (_g (_s (_a (_s _v5 _v1) _v4) (_m 32 _v15)))))))) (_B 12 (_B 10 (_B 9 (_L (_p (_a _v7 (_n 32)))) (_L zI1)) (_B 11 (_L zJK) (_L (_p _v0)))) (_B 14 (_B 13 (_L (_p (_g _v0))) (_L (_p (_s (_a _v1 _v3) _v4)))) (_B 15 (_L qjV) (_L (_al (_p (_g _v6)) (_al (_p _v4) (_p (_s (_a _v5 _v4) (_n 1)))))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L zKJ) (_L zJs)) (_B 19 (_L (_p (_s _v1 _v2))) (_L (_p (_s _v1 (_m 2 _v6)))))) (_B 22 (_B 21 (_L (_p _v6)) (_L zIj)) (_B 23 (_L zKH) (_L (_p _v12))))) (_B 28 (_B 26 (_B 25 (_L zhL) (_L wlQ)) (_B 27 (_L (_p _v2)) (_L wqy))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 16 (_C 15 0 (_J 10 (_V 10 0xc8029c05170a131d122010200c200a190734010100) (_V 10 0xc8029c05171a130d122010200c100a190734010100)) (_V 11 0x78029c0a1ba31905186f14131220103c0d200c0f060100)) (_J 10 (_C 2 0 (_V 8 0x1d1c051727162010200c0d0a0d010100) (_C 7 (-1) (_J 9 (_C 18 (-1) (_J 21 (_V 8 0x31c051707162015200c2d0a13090100) (_V 11 0x1e0029e1d1b051813163c152010200c210ab6093c050100)) (_V 3 0x201e011d0104)) (_Z 9 28)) (_V 9 0x201d031c051707162012200c2d0a2d010100))) (_J 14 (_V 8 0x517271620100d0e200c1d0a0d010100) (_J 15 (_V 8 0x517271620100d0f200c1d0a0d010100) (_J 15 (_V 8 0x5170d160d1120100d0f200c1d0a0100) (_C 1 33 (_C 7 (-1) (_C 18 (-1) (_C 11 16 (_V 7 0x220201f0110010f010a01050103) (_V 4 0x220011d011a0102)) (_V 3 0x201f011e0104)) (_V 9 0x401e0a170e162d13130e400c3a0a5a010200)) (_V 9 0x201d2d1905170716200c1d0a20085a010100))))))) 28 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h11.1,h11.2⟩⟩,⟨⟨h14.1,h14.2⟩,⟨h15.1,h15.2⟩⟩⟩,⟨⟨⟨h16,h17⟩,⟨h19,h20.1⟩⟩,⟨⟨h20.2,h21⟩,⟨h23,h24⟩⟩⟩⟩,⟨⟨⟨⟨h25,h27⟩,⟨h28,h29⟩⟩,⟨⟨h3,h30⟩,⟨h32,h34⟩⟩⟩,⟨⟨⟨h35,h4⟩,⟨h5,h6⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCVB (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=7*k+32*r+23*e+7*w-32*g+52*i-52*v+32*d+5*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-256:=by clear*-gp ge;omega
 have h20:0 <= r-g:=by omega
 have h21:0 <= w+r-2*g\/0 <= r+i-2*g:=by omega
 have h25:0 <= cash:=by clear*-pos floor;omega
 have h26:0 <= cash-8*k+4*w+34+31*i:=by clear*-pos floor;omega
 by_contra! bad65
 have bad:0 <= -1-((7)*k+(32)*r+(23)*e+(7)*w+(-32)*g+(52)*i+(-52)*v+(32)*d+(5)*cash):=by clear*-bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h16,h18,h2,h20,h21,h25,h26,h4,h5,h9]
 ·linarith only[bad,h16,h18,h21,h25,h26,h3,h4,h5,h8]
private theorem uCVC (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=7*k+32*r+23*e+7*w-32*g+52*i-52*v+32*d+5*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h19:0 <= -v\/0 <= e-1:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h20:0 <= k-r+w/\0 <= -(k-r+w):=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h22:0 <= r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23:0 <= d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24:0 <= r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25:0 <= k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h37:0 <= cash:=by clear*-pos floor;omega
 have h38:0 <= cash-8*k+4*w+34+31*i:=by clear*-pos floor;omega
 by_contra! bad65
 have bad:0 <= -1-((7)*k+(32)*r+(23)*e+(7)*w+(-32)*g+(52)*i+(-52)*v+(32)*d+(5)*cash):=by clear*-bad65;omega
 obtain h19|h19:=h19
 ·linarith only[bad,h0,h19,h20,h22,h24,h37,h5]
 ·linarith only[bad,h19,h20,h23,h24,h25,h37,h38,h4]
private theorem uCVD (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-32<=d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=7*k+32*r+23*e+7*w-32*g+52*i-52*v+32*d+5*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= d+32:=by clear*-db;omega
 have h18:0 <= g-256:=by clear*-gp ge;omega
 have h20:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by omega
 have h21:0 <= 2*r+i-4*v-w:=by omega
 have h22:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h25:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by clear*-bl pd;omega
 have h26:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by clear*-bl pd;omega
 have h34:0 <= cash:=by clear*-pos floor;omega
 have h35:0 <= cash-8*k+4*w+34+31*i:=by clear*-pos floor;omega
 by_contra! bad65
 have bad:0 <= -1-((7)*k+(32)*r+(23)*e+(7)*w+(-32)*g+(52)*i+(-52)*v+(32)*d+(5)*cash):=by clear*-bad65;omega
 exact _go 26 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 11 (_B 10 (_L a) (_L (g/3))) (_B 12 (_L ((r-e)/2)) (_L cash))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 7 _v5) (_m 32 _v1)) (_m 23 _v2)) (_m 7 _v4)) (_m (-32) _v0)) (_m 52 _v3)) (_m (-52) _v6)) (_m 32 _v7)) (_m 5 _v12))))) (_L (_p _v9))) (_B 3 (_L wq3) (_B 4 (_L wqY) (_L ws6)))) (_B 8 (_B 6 (_L (_p (_a _v7 (_n 32)))) (_B 7 (_L (_p (_s _v0 (_n 256)))) (_L (_p _v8)))) (_B 9 (_L wte) (_B 10 (_L wsZ) (_L wti))))) (_B 17 (_B 14 (_B 12 (_L wsY) (_B 13 (_L wtb) (_L ws4))) (_B 15 (_L (_p _v6)) (_B 16 (_L (_p _v12)) (_L zhL)))) (_B 20 (_B 18 (_L wlQ) (_B 19 (_L (_p _v2)) (_L wlV))) (_B 21 (_L _0) (_B 22 (_L _0) (_L _0)))))) (_J 12 (_V 12 0x55542934b960a480a182900d880a3c112028cde0b14690a28e9d828815550a1c19b02863a760a040cd8280) (_J 12 (_J 13 (_V 3 0x10d03140206) (_J 13 (_Z 20 13) (_J 13 (_Z 4 13) (_J 13 (_V 12 0x66c80a4f502029244400a441ee029026600a3c27a428dd7b80a219b202870a5f0a189380284d7b80a0424e0280) (_C 11 85 (_V 11 0x1b80a581460291281009900a38bc34482c061828a9d062004dc030800) (_V 11 0x7604039601d4900e4805758039110400a40456028f16210a35fe5429427000a2c134ea0385ec080a081ae0280)))))) (_V 12 0x55542934b960a480a182900d880a3c19b028cde0b14690a28e9d828815550a1c11202863a760a040cd8280))) 20 ⟨⟨⟨⟨bad,h10⟩,⟨h11.1,⟨h11.2,h16⟩⟩⟩,⟨⟨h17,⟨h18,h2⟩⟩,⟨h20.1,⟨h20.2,h21⟩⟩⟩⟩,⟨⟨⟨h22,⟨h25,h26⟩⟩,⟨h3,⟨h34,h35⟩⟩⟩,⟨⟨h4,⟨h5,h9⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCG2 (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=5) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=7*k+32*r-29*e+7*w-32*g+52*i-52*v+32*((2:ℤ)^l*D)+52*(if 0<g then e else 0)+5*cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:256∣g:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:256∣z:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:32∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:32∣k-r+w:=by
  have hu:32∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-32<=(2:ℤ)^l*D:=by rw[mid];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact uCVA st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt pos floor
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCVB st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt pos floor
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 ·have pay:=uCVC st an dv16 te par dp ge ve kn vr lg db gp pd pt pos floor
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCVD st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt pos floor
 rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongLow69
section ProofsTLongArc69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCT8 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=26*k+26*r-52*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low:i=0-> r=1-> w<=0:=by
  intro i0 r0
  clear*-i0 r0 wi sharp te so bn vn
  omega
 clear*-ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0/\v=0\/e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1<;>omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0<;>omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCT9 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=26*k+26*r+5*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-128:=by omega
 have h20:0 <= r-g:=by omega
 have h21:0 <= w+r-2*g\/0 <= r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <= -1-((26)*k+(26)*r+(5)*e+(-5)*w+(-26)*g+(47)*i+(-79)*v+(26)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem uCUA (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=26*k+26*r+5*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h22:0 <= r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23:0 <= d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24:0 <= r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34:0 <= d-g\/0 <= r-15:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36:0 <= 3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad:0 <= -1-((26)*k+(26)*r+(5)*e+(-5)*w+(-26)*g+(47)*i+(-79)*v+(26)*d):=by clear*-bad65;omega
 obtain h34|h34:=h34
 ·linarith only[bad,h2,h22,h24,h34,h36,h5,h8,h9]
 ·linarith only[bad,h0,h2,h23,h34,h36,h4,h5,h9]
private theorem uCUB (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=26*k+26*r+5*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= d+16:=by omega
 have h18:0 <= g-128:=by omega
 have h20:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by omega
 have h21:0 <= 2*r+i-4*v-w:=by omega
 have h22:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0 <= -v\/0 <= a-1/\0 <= 1-a:=by omega
 have h25:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by clear*-bl pd;omega
 have h26:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by clear*-bl pd;omega
 have h31:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= 3*(g/3)-g:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right
  clear*-ze wm ie
  omega
 by_contra! bad65
 have bad:0 <= -1-((26)*k+(26)*r+(5)*e+(-5)*w+(-26)*g+(47)*i+(-79)*v+(26)*d):=by clear*-bad65;omega
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 10 (_L a) (_B 11 (_L (g/3)) (_L ((r-e)/2)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 26 _v5) (_m 26 _v1)) (_m 5 _v2)) (_m (-5) _v4)) (_m (-26) _v0)) (_m 47 _v3)) (_m (-79) _v6)) (_m 26 _v7))))) (_B 2 (_L (_p _v3)) (_L (_p _v9)))) (_B 4 (_L wq3) (_B 5 (_L wqY) (_L ws6)))) (_B 9 (_B 7 (_L (_p (_a _v7 (_n 16)))) (_B 8 (_L zgF) (_L (_p _v8)))) (_B 11 (_B 10 (_L wte) (_L wsZ)) (_B 12 (_L wti) (_L wsY))))) (_B 20 (_B 16 (_B 14 (_L zbU) (_B 15 (_L wtb) (_L ws4))) (_B 18 (_B 17 (_L (_p _v6)) (_L wsO)) (_B 19 (_L wlQ) (_L (_p _v2))))) (_B 23 (_B 21 (_L wqy) (_B 22 (_L wlV) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_J 14 (_V 11 0x9c153c1324120d0e480ba8099c080b07a8023c010c00) (_J 14 (_J 17 (_C 11 42 (_J 15 (_V 3 0x10f03160207) (_J 15 (_Z 22 15) (_J 15 (_Z 5 15) (_J 15 (_V 11 0x2818041514140c121c10010f0c0904080f0714040c02) (_V 11 0x50181414401174100d0f3c0b400a1a070d0528040400))))) (_J 15 (_V 3 0x10f03160207) (_J 15 (_Z 22 15) (_J 15 (_Z 5 15) (_J 15 (_V 11 0x14c0a55904ff048483c05e0289014c0a20141d041405e0282c4011400) (_J 13 (_C 1 86 (_C 3 0 (_V 10 0x3c1a281914137c1138100d0f7c0a1a070d050400) (_V 10 0x50029a04400a600df0293410f012d0a5818b028d7c0c0b700a1808802831400)) (_V 9 0x2200a640570293410f012d0a5818b028d7c0c0b700a1805002811400)) (_V 11 0x1280a63e04c06d0291410f25167419440b02280a280cc028694031400))))))) (_Z 23 17)) (_V 11 0x6815281318120d0e300b700968080307700228010800))) 22 ⟨⟨⟨⟨bad,⟨h0,h10⟩⟩,⟨h11.1,⟨h11.2,h16⟩⟩⟩,⟨⟨h17,⟨h18,h2⟩⟩,⟨⟨h20.1,h20.2⟩,⟨h21,h22⟩⟩⟩⟩,⟨⟨⟨h23,⟨h25,h26⟩⟩,⟨⟨h3,h31⟩,⟨h4,h5⟩⟩⟩,⟨⟨h6,⟨h9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCGr (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=4):
  0<=26*k+26*r-52*e-5*w-26*g+47*i-79*v+26*((2:ℤ)^l*D)+57*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-16<=(2:ℤ)^l*D:=by rw[mid];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact uCT8 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCT9 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 ·have pay:=uCUA st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUB st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUW (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=57*k+57*r-114*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low:i=0-> r=1-> w<=0:=by
  intro i0 r0
  clear*-i0 r0 wi sharp te so bn vn
  omega
 clear*-ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0/\v=0\/e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1<;>omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0<;>omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0<;>omega
    omega
   ·by_cases n:k<0
    ·have pw:1<=w:=by omega
     omega
    ·omega
private theorem uCUX (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=57*k+57*r-15*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-128:=by omega
 have h20:0 <= r-g:=by omega
 have h21:0 <= w+r-2*g\/0 <= r+i-2*g:=by omega
 by_contra! bad65
 have bad:0 <= -1-((57)*k+(57)*r+(-15)*e+(-11)*w+(-57)*g+(129)*i+(-138)*v+(57)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private theorem uCUY (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=57*k+57*r-15*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h22:0 <= r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23:0 <= d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25:0 <= k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h33:0 <= d-g+r\/0 <= -i\/0 <= r-3:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36:0 <= 3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad:0 <= -1-((57)*k+(57)*r+(-15)*e+(-11)*w+(-57)*g+(129)*i+(-138)*v+(57)*d):=by clear*-bad65;omega
 exact _go 14 (_B 4 (_B 2 (_B 1 (_L g) (_L r)) (_B 3 (_L e) (_L i))) (_B 6 (_B 5 (_L w) (_L k)) (_B 7 (_L v) (_B 8 (_L d) (_L b))))) (_B 5 (_B 2 (_B 1 (_L qfT) (_L (_p _v8))) (_B 3 (_L zKm) (_B 4 (_L zwD) (_L znZ)))) (_B 7 (_B 6 (_L qg6) (_L zmB)) (_B 8 (_L wlQ) (_B 9 (_L zc6) (_L wlV))))) (_J 5 (_V 8 0x21090b0821055e042d035d0221010300) (_J 5 (_V 8 0x21090b0821055e042d037e0221010300) (_V 9 0x37093707160616056d044b03d2024d010500))) 10 ⟨⟨⟨bad,h2⟩,⟨h22,⟨h23,h25⟩⟩⟩,⟨⟨h33,h36⟩,⟨h4,⟨h8,h9⟩⟩⟩⟩ (by decide +kernel)
private theorem uCUZ (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w):
  0<=57*k+57*r-15*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h5:0 <= e:=by clear*-en;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= d+16:=by omega
 have h18:0 <= g-128:=by omega
 have h20:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by omega
 have h21:0 <= 2*r+i-4*v-w:=by omega
 have h22:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0 <= -v\/0 <= a-1/\0 <= 1-a:=by omega
 have h25:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by clear*-bl pd;omega
 have h26:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by clear*-bl pd;omega
 have h31:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= 3*(g/3)-g:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right
  clear*-ze wm ie
  omega
 by_contra! bad65
 have bad:0 <= -1-((57)*k+(57)*r+(-15)*e+(-11)*w+(-57)*g+(129)*i+(-138)*v+(57)*d):=by clear*-bad65;omega
 exact _go 19 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 10 (_L a) (_B 11 (_L (g/3)) (_L ((r-e)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L qfT) (_B 2 (_L (_p _v3)) (_L (_p _v9)))) (_B 5 (_B 4 (_L wq3) (_L wqY)) (_B 6 (_L ws6) (_L (_p (_a _v7 (_n 16))))))) (_B 10 (_B 8 (_L zgF) (_B 9 (_L (_p _v8)) (_L wte))) (_B 12 (_B 11 (_L wsZ) (_L wti)) (_B 13 (_L wsY) (_L zbU))))) (_B 21 (_B 17 (_B 15 (_L wtb) (_B 16 (_L ws4) (_L (_p _v6)))) (_B 19 (_B 18 (_L wsO) (_L (_p _v2))) (_B 20 (_L wqy) (_L wlV)))) (_B 25 (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_J 14 (_V 11 0x201029402e00a4eac3ab03006c028b09f80a2420102888d0709f80a081cc02814800) (_J 14 (_J 17 (_J 15 (_V 3 0x10f03150207) (_J 15 (_Z 21 15) (_J 15 (_Z 5 15) (_J 15 (_V 11 0x5b00a50096029301300a413c3c19c028905b00a20501c047428506700a080c602812800) (_C 5 91 (_C 11 42 (_V 11 0x58029801280a4c07a029102480a40e43ce02c07a028a72073905b0040800) (_C 9 1 (_V 11 0x86029903c00a6006a029708100a441bc029001190a3c28a028a01080a1b0c1407802832000) (_C 4 171 (_V 6 0x101a08190817010f08091b07) (_J 13 (_C 3 0 (_C 5 90 (_V 7 0xa1b021a081c0412010f020c0307) (_V 10 0x14069c8706c46b8570c343c306c28178828681010200)) (_V 10 0x9880a6c16c029802980a48047428fd915010c0a30159028b0fb00a180b602832800)) (_Z 27 25))))) (_V 9 0xb017781301700a448c3d1c5405c028a04000a1804a02810800)))))) (_Z 22 17)) (_V 11 0x402029405c00a4c080428e01580a300d8028b13f00a2440202886f0713f00a0839802819000))) 21 ⟨⟨⟨⟨bad,⟨h0,h10⟩⟩,⟨⟨h11.1,h11.2⟩,⟨h16,h17⟩⟩⟩,⟨⟨h18,⟨h2,h20.1⟩⟩,⟨⟨h20.2,h21⟩,⟨h22,h23⟩⟩⟩⟩,⟨⟨⟨h25,⟨h26,h3⟩⟩,⟨⟨h31,h5⟩,⟨h6,h9⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCGs (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=4):
  0<=57*k+57*r-114*e-11*w-57*g+129*i-138*v+57*((2:ℤ)^l*D)+99*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-16<=(2:ℤ)^l*D:=by rw[mid];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact uCUW st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUX st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 ·have pay:=uCUY st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCUZ st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUy (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=19*k+21*r-40*e-3*w-21*g+38*i-49*v+21*d+1*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h15:0 <= k-r+w-16*((k-r+w)/16)/\0 <= -(k-r+w-16*((k-r+w)/16)):=by clear*-pt;omega
 have h16:0 <= d+16:=by clear*-db;omega
 have h17:0 <= -i\/0 <= -e:=by clear*-ne ii vn iv;omega
 have h19:0 <= -v\/0 <= -e:=by clear*-ne ii vn iv;omega
 have h20:0 <= g/\0 <= -(g):=by clear*-g0;omega
 have h21:0 <= r+i-w:=by clear*-wi;omega
 have h23:0 <= -v\/0 <= r-2/\0 <= -w:=by clear*-vn ii iv z3;omega
 have h25:0 <= d+k-r+w\/0 <= d-k+r-w:=by clear*-zl;omega
 have h26:0 <= w+2*k+3*i-e:=by clear*-ii te er eu zero k0;omega
 have h27:0 <= w+2*k+3*i-3*v:=by clear*-ii vn iv z3 zero k0 so bn;omega
 have h28:0 <= r-e:=by clear*-er eu en rn;omega
 have h29:0 <= r-2*v:=by clear*-iv ii vn z3 rn;omega
 have h30:0 <= d+r+2*i-e\/0 <= d+k+i:=by clear*-zl wi zero ii te er eu k0;omega
 have h31:0 <= k+w+i:=by clear*-ii k0 zero;omega
 have h32:0 <= k+w+i-v:=by clear*-ii k0 zero z3 so bn vn iv;omega
 have h34:0 <= cash:=by clear*-pos floor;omega
 have h35:0 <= cash-8*k+4*w+34+31*i:=by clear*-pos floor;omega
 by_contra! bad65
 have bad:0 <= -1-((19)*k+(21)*r+(-40)*e+(-3)*w+(-21)*g+(38)*i+(-49)*v+(21)*d+(1)*cash):=by clear*-bad65;omega
 exact _go 14 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 5 (_B 4 (_L i) (_L w)) (_B 6 (_L k) (_L v)))) (_B 10 (_B 8 (_L d) (_B 9 (_L b) (_L (0:ℤ)))) (_B 12 (_B 11 (_L (0:ℤ)) (_L ((r-e)/2))) (_B 13 (_L cash) (_L ((k-r+w)/16)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 19 _v5) (_m 21 _v1)) (_m (-40) _v2)) (_m (-3) _v4)) (_m (-21) _v0)) (_m 38 _v3)) (_m (-49) _v6)) (_m 21 _v7)) (_m 1 _v12))))) (_L (_p _v3))) (_B 3 (_L wq3) (_L wqY))) (_B 6 (_B 5 (_L zIr) (_L zKZ)) (_B 7 (_L (_p (_a _v7 (_n 16)))) (_L zI1)))) (_B 12 (_B 10 (_B 9 (_L zJK) (_L (_p _v8))) (_B 11 (_L (_p _v0)) (_L (_p (_g _v0))))) (_B 14 (_B 13 (_L (_p (_s (_a _v1 _v3) _v4))) (_L qjV)) (_B 15 (_L zKJ) (_L (_p (_s (_a (_a _v4 (_m 2 _v5)) (_m 3 _v3)) _v2))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L zJs) (_L (_p (_s _v1 _v2)))) (_B 19 (_L (_p (_s _v1 (_m 2 _v6)))) (_L (_p _v6)))) (_B 22 (_B 21 (_L zIj) (_L (_p (_a (_a _v5 _v4) _v3)))) (_B 23 (_L zKH) (_L (_p _v12))))) (_B 28 (_B 26 (_B 25 (_L zhL) (_L wlQ)) (_B 27 (_L wqy) (_L zc6))) (_B 30 (_B 29 (_L wlV) (_L _0)) (_B 31 (_L _0) (_L _0)))))) (_J 14 (_J 7 (_J 8 (_C 5 0 (_V 11 0x2e1d161c011727132811150e020c150b16091e070100) (_C 13 0 (_V 11 0x60029e161d161a01171211150e150b3108180526010100) (_V 11 0x601e1a1a01180e11150e220c150b31081b0706040100))) (_J 13 (_C 13 0 (_V 11 0x201d01171212150e0d0d160c150b2808020510010100) (_V 11 0x601d01180e12150e150d220c150b28081b0706040100)) (_V 10 0x11803176212540e641d460d540ba00879010400))) (_C 13 0 (_V 12 0x98029d0d1c061779127e0e5d0c7e0b0d09f007260560010600) (_V 11 0x601d1b1901180b120311150e220c150b250706040100))) (_J 7 (_J 8 (_C 2 0 (_V 10 0x241d011c01170f10040f150e150b010916070100) (_C 5 0 (_V 7 0x41e011d011c0413010f01090607) (_J 20 (_V 9 0x161e161a01171214030e150b310802010100) (_C 13 (-1) (_V 11 0x54029f011e281a011712161514150b1f08010715050100) (_V 11 0x48029f161e161a01171211150e150b3108120426010100))))) (_V 10 0x11c01170f10040f150e150b0109240816070100)) (_C 3 0 (_V 10 0x161d011c01170f10040f150e150b010924070100) (_C 13 (-1) (_C 11 7 (_V 8 0x21f101e011901150113010701050103) (_V 12 0x2a1f351d031c0d1b25190117150b03091307150615020100)) (_V 11 0x48029e1d1d161b0d1901171212150e150b280712040100))))) 29 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h11.1,h11.2⟩⟩,⟨⟨h15.1,h15.2⟩,⟨h16,h17⟩⟩⟩,⟨⟨⟨h19,h2⟩,⟨h20.1,h20.2⟩⟩,⟨⟨h21,h23⟩,⟨h25,h26⟩⟩⟩⟩,⟨⟨⟨⟨h27,h28⟩,⟨h29,h3⟩⟩,⟨⟨h30,h31⟩,⟨h32,h34⟩⟩⟩,⟨⟨⟨h35,h4⟩,⟨h6,h8⟩⟩,⟨⟨h9,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCUz (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=19*k+21*r+6*e-3*w-21*g+38*i-49*v+21*d+1*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-128:=by omega
 have h20:0 <= r-g:=by omega
 have h21:0 <= w+r-2*g\/0 <= r+i-2*g:=by omega
 have h25:0 <= cash:=by clear*-pos floor;omega
 have h26:0 <= cash-8*k+4*w+34+31*i:=by clear*-pos floor;omega
 by_contra! bad65
 have bad:0 <= -1-((19)*k+(21)*r+(6)*e+(-3)*w+(-21)*g+(38)*i+(-49)*v+(21)*d+(1)*cash):=by clear*-bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h16,h18,h2,h20,h21,h25,h26,h4,h5,h9]
 ·linarith only[bad,h16,h18,h2,h21,h25,h26,h4,h5,h8,h9]
private theorem uCU0 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=19*k+21*r+6*e-3*w-21*g+38*i-49*v+21*d+1*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h22:0 <= r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25:0 <= k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h33:0 <= d-g+r\/0 <= -i\/0 <= r-3:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36:0 <= 3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h37:0 <= cash:=by clear*-pos floor;omega
 by_contra! bad65
 have bad:0 <= -1-((19)*k+(21)*r+(6)*e+(-3)*w+(-21)*g+(38)*i+(-49)*v+(21)*d+(1)*cash):=by clear*-bad65;omega
 exact _go 12 (_B 6 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 4 (_L i) (_B 5 (_L w) (_L k)))) (_B 9 (_B 7 (_L v) (_B 8 (_L d) (_L b))) (_B 11 (_B 10 (_L (0:ℤ)) (_L (0:ℤ))) (_B 12 (_L (0:ℤ)) (_L cash))))) (_B 5 (_B 2 (_B 1 (_L qlJ) (_L (_p _v8))) (_B 3 (_L zKm) (_B 4 (_L znZ) (_L qg6)))) (_B 8 (_B 6 (_L zmB) (_B 7 (_L (_p _v12)) (_L wlQ))) (_B 9 (_L (_p _v2)) (_B 10 (_L zc6) (_L wlV))))) (_J 4 (_V 9 0x90a0209120803060f042503300209010300) (_J 4 (_V 9 0x90a0209120803060f0425033f0209010300) (_V 10 0xf0a1e0819070506070507042c03690216010500))) 11 ⟨⟨⟨bad,h2⟩,⟨h22,⟨h25,h33⟩⟩⟩,⟨⟨h36,⟨h37,h4⟩⟩,⟨h5,⟨h8,h9⟩⟩⟩⟩ (by decide +kernel)
private theorem uCU1 (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-16<=d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=19*k+21*r+6*e-3*w-21*g+38*i-49*v+21*d+1*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h12:0 <= a-2*(a/2)/\0 <= 1+2*(a/2)-a:=by clear*-an;omega
 have h15:0 <= k-r+w-16*((k-r+w)/16)/\0 <= -(k-r+w-16*((k-r+w)/16)):=by clear*-pt;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= d+16:=by omega
 have h18:0 <= g-128:=by omega
 have h20:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by omega
 have h21:0 <= 2*r+i-4*v-w:=by omega
 have h22:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h23:0 <= -v\/0 <= a-1/\0 <= 1-a:=by omega
 have h25:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by clear*-bl pd;omega
 have h26:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by clear*-bl pd;omega
 have h31:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= 3*(g/3)-g:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right
  clear*-ze wm ie
  omega
 have h34:0 <= cash:=by clear*-pos floor;omega
 have h35:0 <= cash-8*k+4*w+34+31*i:=by clear*-pos floor;omega
 by_contra! bad65
 have bad:0 <= -1-((19)*k+(21)*r+(6)*e+(-3)*w+(-21)*g+(38)*i+(-49)*v+(21)*d+(1)*cash):=by clear*-bad65;omega
 exact _go 23 (_B 7 (_B 3 (_B 1 (_L g) (_B 2 (_L r) (_L e))) (_B 5 (_B 4 (_L i) (_L w)) (_B 6 (_L k) (_L v)))) (_B 11 (_B 9 (_B 8 (_L d) (_L b)) (_B 10 (_L a) (_L (g/3)))) (_B 13 (_B 12 (_L ((r-e)/2)) (_L cash)) (_B 14 (_L ((k-r+w)/16)) (_L (a/2)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L qlJ) (_L (_p _v3))) (_B 3 (_L (_p _v9)) (_L wq3))) (_B 6 (_B 5 (_L wqY) (_L (_p (_s _v9 (_m 2 _v14))))) (_B 7 (_L zLs) (_L zIr)))) (_B 12 (_B 10 (_B 9 (_L zKZ) (_L ws6)) (_B 11 (_L (_p (_a _v7 (_n 16)))) (_L zgF))) (_B 14 (_B 13 (_L (_p _v8)) (_L wte)) (_B 15 (_L wsZ) (_B 16 (_L wti) (_L wsY)))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L zbU) (_L wtb)) (_B 20 (_L ws4) (_L (_p _v6)))) (_B 23 (_B 22 (_L wsO) (_L (_p _v12))) (_B 24 (_L zhL) (_L wlQ)))) (_B 29 (_B 27 (_B 26 (_L (_p _v2)) (_L wlV)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 18 (_V 12 0x1f6d029a615c0a67b05c2fb02960b3d0a4828982901fa20a3e977028d7db40a3028ac28ba5dc0a083360280) (_J 18 (_J 21 (_C 13 11 (_C 1 85 (_C 11 42 (_J 19 (_V 3 0x113031b020b) (_J 19 (_Z 27 19) (_J 19 (_Z 9 19) (_J 19 (_V 9 0x141e041a0c181c1401130c0d040c0f0b0c02) (_V 12 0x1200a7c605805c029502780a50e44ec03c058028e5c0b3f09900410021800))))) (_V 4 0x21f011e01190103)) (_C 14 0 (_J 19 (_V 3 0x113031b020b) (_J 19 (_Z 27 19) (_J 19 (_Z 9 19) (_J 19 (_V 12 0x1f00a6bc064a0586050744c098028d01f00a30282da424098028220012800) (_V 12 0xb3c029f2fc80a7845c0299801702680a58bde029507670a4c622c29b45f00a3804058038a16780a180ba0280))))) (_C 5 90 (_J 19 (_V 3 0x113031b020b) (_J 19 (_Z 27 19) (_J 19 (_Z 9 19) (_J 19 (_V 13 0x130029f01f00a6bc064a0586050744c098028d01f00a30282da424098028520012800) (_C 3 0 (_V 10 0x88217820101f3019081518140f131810550b0805) (_V 10 0xa280a840e0029e02500a641ea029828165f1301f30a6ec0404b8028a2800)))))) (_J 17 (_V 13 0xaf60a800cb029f23700a7407f82994e17071601960a540f3429b0b830a44958428a02370a2006582855500) (_V 3 0x21f01210105))))) (_V 12 0x8e8029d01160a647858069829502c60a6cc440cc3c05b028e18a60a2808e82873a021e00)) (_Z 28 21)) (_V 12 0x156029a04280a66405af4499040063028f07280a34156028c330b07280a0807602819000))) 27 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h10,h11.1⟩⟩,⟨⟨h11.2,h12.1⟩,⟨h12.2,h15.1⟩⟩⟩,⟨⟨⟨h15.2,h16⟩,⟨h17,h18⟩⟩,⟨⟨h2,h20.1⟩,⟨h20.2,⟨h21,h22⟩⟩⟩⟩⟩,⟨⟨⟨⟨h23,h25⟩,⟨h26,h3⟩⟩,⟨⟨h31,h34⟩,⟨h35,h4⟩⟩⟩,⟨⟨⟨h5,h9⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCGt (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=4) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=19*k+21*r-40*e-3*w-21*g+38*i-49*v+21*((2:ℤ)^l*D)+46*(if 0<g then e else 0)+1*cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-16<=(2:ℤ)^l*D:=by rw[mid];norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega: ¬0<g),mul_zero,add_zero]
  exact uCUy st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt pos floor
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUz st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt pos floor
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 ·have pay:=uCU0 st an dv16 te par dp ge ve kn vr lg db gp pd pt pos floor
  rw[if_pos (by omega:0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=uCU1 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt pos floor
 rw[if_pos (by omega:0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongArc69
end
