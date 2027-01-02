import ProximityPrize.SubmissionBinaryLower.ProbePass72
import ProximityPrize.SubmissionBinaryLower.Narrow61Base
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.NarrowPair74
import ProximityPrize.SubmissionBinaryLower.ShiftPass73
import ProximityPrize.SubmissionBinaryLower.FinalTiny73
import ProximityPrize.SubmissionBinaryLower.TransferF73
import ProximityPrize.SubmissionBinaryLower.FinalJoint73
import ProximityPrize.SubmissionBinaryLower.JointEleven73
import ProximityPrize.SubmissionBinaryLower.Layer74
set_option Elab.async false
set_option linter.all false
section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.DE.umB.proof81
open Fq uk4 ufC
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F R:Type} [Field F] [CommRing R] [Algebra F R]
section
variable [CharP R 2](η:BF64 →+* F)
private theorem short(M:Submodule F R)(y:R)(hy:∀i:ℕ,i<3->y^i∈M)
  (cs:List BF64)(i:ℕ)(h:i+cs.length<=2):
  leval ((algebraMap F R).comp η) cs (y^(2^i))∈M:=by
 induction cs generalizing i with
 | nil=>exact M.zero_mem
 | cons c cs ih=>
  rw[List.length_cons] at h
  rw[leval,<-pow_mul,<-pow_succ]
  refine M.add_mem ?_ (ih _ (by omega))
  have lt:2^i<3:=by
   have g:2^i<=(2:ℕ)^1:=Nat.pow_le_pow_right (by decide) (by omega)
   omega
  simpa only [Algebra.smul_def,RingHom.comp_apply] using M.smul_mem (η c) (hy _ lt)
theorem narrow{hs:List BF64}(cert:aSI 6 2 hs)
  (x:R)(α:F)(xp:x^(2^(6+2))=algebraMap F R α) :
  let y:=leval ((algebraMap F R).comp η) hs x
  (∀M:Submodule F R,(∀i:ℕ,i<64->x^i∈M)->(∀j:ℕ,j<3->y^j∈M)->(x^(2^6))∈M)/\(∀M:Submodule F R,(∀i:ℕ,i<64->x^i∈M)->(∀j:ℕ,j<3->y^j∈M)->(y^(2^2))∈M):=by
 intro y
 have step (M:Submodule F R)(hx:∀i:ℕ,i<2^6->x^i∈M)(hy:∀j:ℕ,j<3->y^j∈M)
   (q cs:List BF64)(cl:cs.length<=2)(cc:clean 6 (6+2) 0 (plus q (mix cs hs))) :
   leval ((algebraMap F R).comp η) q x∈M:=by
  have high (i:ℕ)(hi:6+2<=i):x^(2^i)∈M:=by
   obtain⟨v,rfl⟩:=Nat.exists_eq_add_of_le hi
   rw[pow_add,pow_mul,xp,<-map_pow]
   simpa only [Algebra.smul_def,pow_zero,mul_one] using
    M.smul_mem (α^(2^v)) (hx 0 (by positivity))
  have v:=fRf η M x hx high _ 0 cc
  have u:=short η M y hy cs 0 (by simpa using cl)
  simp only[pow_zero,pow_one,afO,dDn] at v u
  simpa only [y,add_sub_cancel_right] using M.sub_mem v u
 constructor
 ·intro M hx hy
  have w:=step M hx hy _ _ cert.cl cert.cu
  simpa [avk,leval] using w
 ·intro M hx hy
  have w:=step M hx hy _ _ cert.dl cert.du
  simpa only [avk,y] using w
end
variable [CharP F 2]
private theorem fS5(q:F[X])(M:Submodule F (AdjoinRoot q))(t:F[X])(k:ℕ)
 (hk:t.natDegree<k)(hx:∀i:ℕ,i<k->(AdjoinRoot.root q)^i∈M):
 AdjoinRoot.mk q t∈M:=by
 rw[as_sum_range_C_mul_X_pow t,map_sum]
 apply M.sum_mem
 intro i hi
 rw[map_mul,AdjoinRoot.mk_C,map_pow,AdjoinRoot.mk_X]
 have lt:=Finset.mem_range.mp hi
 simpa only[Algebra.smul_def,AdjoinRoot.algebraMap_eq] using M.smul_mem (t.coeff i) (hx i (by omega))
theorem liH[CharP F 2](η:BF64 →+* F){hs:List BF64}
  (cert:aSI 6 2 hs)(T:F[X])(ht:T.natDegree<=16)(α:F):
  let q:F[X]:=(Polynomial.X-C α)^(2^(6+2))
  LinearIndependent F (xy (AdjoinRoot.root q) (AdjoinRoot.mk q (linear η hs+T)) (2^6) (2^2)):=by
 intro q
 have deg:q.natDegree=2^(6+2):=by unfold q;rw[natDegree_pow,natDegree_X_sub_C,mul_one]
 have hq:q.degree≠0:=fun z=>by
  have v:q.natDegree=0:=by rw[natDegree,z];rfl
  rw[deg] at v
  exact(by positivity:0<(2:ℕ)^(6+2)).ne' v
 haveI:CharP (AdjoinRoot q) 2:=charP_of_injective_ringHom (AdjoinRoot.coe_injective hq) 2
 have xp:(AdjoinRoot.root q)^(2^(6+2))=algebraMap F (AdjoinRoot q) (α^(2^(6+2))):=by
  have u:=AdjoinRoot.mk_self (f:=q)
  change AdjoinRoot.mk q ((Polynomial.X-C α)^(2^(6+2)))=0 at u
  rw[map_pow,map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_pow_char_pow,sub_eq_zero] at u
  rw[map_pow];exact u
 have eq:AdjoinRoot.mk q (linear η hs)=leval ((algebraMap F (AdjoinRoot q)).comp η) hs (AdjoinRoot.root q):=by
  rw[<-AdjoinRoot.aeval_eq,aeval_def,u0T]
 have s:=narrow η cert _ _ xp
 rw[<-eq] at s
 let x:=AdjoinRoot.root q
 let y:=AdjoinRoot.mk q (linear η hs)
 let u:=AdjoinRoot.mk q T
 have pow (M:Submodule F (AdjoinRoot q))(hx:∀i:ℕ,i<64->x^i∈M)
   (hy:∀i:ℕ,i<4->(y+u)^i∈M):
   ∀i:ℕ,i<3->y^i∈M:=by
  have ps (r:ℕ)(hr:2^r<=2):y^(2^r)∈M:=by
   have a:=hy (2^r) (by omega)
   rw[add_pow_char_pow _ _ 2] at a
   have b:u^(2^r)∈M:=by
    unfold u;rw[<-map_pow]
    apply fS5 q M _ 64 _ hx
    rw[natDegree_pow]
    exact lt_of_le_of_lt (Nat.mul_le_mul hr ht) (by decide)
   simpa using M.sub_mem a b
  intro i hi
  interval_cases i
  ·simpa using hy 0 (by decide)
  ·exact ps 0 (by decide)
  ·exact ps 1 (by decide)
 rw[map_add]
 apply itq _ _ (by decide) (by decide)
 ·intro M hx hy
  apply s.1 M hx
  exact pow M hx hy
 ·intro M hx hy
  change (y+u)^(2^2)∈M
  rw[add_pow_char_pow _ _ 2]
  have w:=pow M hx hy
  refine M.add_mem (s.2 M hx w) ?_
  unfold u;rw[<-map_pow]
  apply fS5 q M _ 65
  ·rw[natDegree_pow];omega
  intro i hi
  by_cases small:i<64
  ·exact hx i small
  have h:i=2^6:=by omega
  rw[h];exact s.1 M hx w
 ·intro M gen u _
  obtain⟨p,rfl⟩:=AdjoinRoot.mk_surjective u
  rw[as_sum_range_C_mul_X_pow p,map_sum]
  apply M.sum_mem
  intro i _
  rw[map_mul,AdjoinRoot.mk_C,map_pow,AdjoinRoot.mk_X]
  simpa only [Algebra.smul_def,AdjoinRoot.algebraMap_eq] using M.smul_mem (p.coeff i) (gen i)
 ·have qn:q≠0:=by intro z;rw[z,natDegree_zero] at deg;exact(by positivity:0<(2:ℕ)^(6+2)).ne deg
  rw[(AdjoinRoot.powerBasis qn).finrank,AdjoinRoot.powerBasis_dim,deg,pow_add]
theorem lXF[CharP F 2](η:BF64 →+* F){a b:ℕ}(ha:a=6)(hb:b=2){hs:List BF64}
  (cert:aSI 6 2 hs)(T:F[X])(ht:T.natDegree<=16){e:F[X]}(ep:0<e.natDegree)
  (c:Fin (2^a)×Fin (2^b)->F)
  (dv:e^(2^(a+b)) ∣ ∑ i,C (c i)*xy Polynomial.X (linear η hs+T) (2^a) (2^b) i) :
  ∀i,c i=0:=by
 let L:=AlgebraicClosure F
 let σ:=algebraMap F L
 have dp:(e.map σ).degree≠0:=by
  intro z
  have h:(e.map σ).natDegree=0:=by rw[natDegree,z];rfl
  rw[natDegree_map] at h
  omega
 obtain⟨α,ar⟩:=IsAlgClosed.exists_root (e.map σ) dp
 let q:L[X]:=(Polynomial.X-C α)^(2^(a+b))
 let φ:F[X]→+*L[X]:=mapRingHom σ
 let ψ:L[X]→+*AdjoinRoot q:=AdjoinRoot.mk q
 have d':q∣φ (∑ i,C (c i)*xy Polynomial.X (linear η hs+T) (2^a) (2^b) i):=by
  refine dvd_trans ?_ (map_dvd φ dv)
  rw[map_pow]
  exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr ar) _
 have z:=AdjoinRoot.mk_eq_zero.mpr d'
 have hh:φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear
  rw[bsz]
  have cm:φ.comp (C.comp η)=C.comp (σ.comp η):=by
   ext t
   simp[φ]
  rw[cm]
  simp[φ]
 have eq:∑ i,σ (c i) • xy (AdjoinRoot.root q) (ψ (linear (σ.comp η) hs+T.map σ)) (2^a) (2^b) i=0:=by
  rw[map_sum,map_sum] at z
  refine Eq.trans (Finset.sum_congr rfl ?_) z
  intro i _
  unfold xy
  simp only[Algebra.smul_def,map_mul,map_pow,map_add,hh]
  simp[φ,ψ,AdjoinRoot.algebraMap_eq]
 subst a b
 intro i
 exact σ.injective ((Fintype.linearIndependent_iff.mp (liH (σ.comp η) cert (T.map σ) (by rw[natDegree_map];exact ht) α)
  (fun i=>σ (c i)) eq i).trans (map_zero σ).symm)
variable {S:Source F}{D:ℕ}{l p:F[X]}
theorem iG3(η:BF64 →+* F){a b:ℕ}{hs:List BF64}
  (ha:a=6)(hb:b=2)(cert:aSI 6 2 hs)(T:F[X])(ht:T.natDegree<=16)
  (f:Frame S (2^(a+b)) D (linear η hs) l p)
  (hd:(linear η hs+T).natDegree=D)(ep:0<S.e.natDegree)(m k c n r M:ℕ)
  (em:2^b=m+1)(ek:2^a=k+1)(e0:GQ S 1 0 c 1)(e1:GQ S 1 0 c (linear η hs+T))
  (pos:0<r)(low:r<=2^(a+b))(high:k+m*D+n*S.U.natDegree<(M+1)*r)
  (count:(m*c+k+1)*r<(n+1)*((k+1)*(m+1))):Pb S M:=by
 let h:=linear η hs+T
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let I:=Fin (2^a)×Fin (2^b)
 let v:=S.e^S.ℓ
 let R (z:Fin (n+1)×I):=xy Polynomial.X h (2^a) (2^b) z.2*S.U^z.1.val*v^(n-z.1.val)
 have pk (z:Fin (n+1)×I):GQ S m (n*S.ℓ) (m*c+k) (R z):=by
  have d1:z.2.1.val<=k:=by have:=z.2.1.isLt;omega
  have d2:z.2.2.val<=m:=by have:=z.2.2.isLt;omega
  have p1:GQ S m 0 (m*c) (h^z.2.2.val):=by
   have u:=(e0.pow (m-z.2.2.val)).mul (e1.pow z.2.2.val)
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <-add_mul,Nat.sub_add_cancel d2] at u
   exact u
  have p2:GQ S m 0 (m*c+k) (xy Polynomial.X h (2^a) (2^b) z.2):=by
   rw[xy,mul_comm (Polynomial.X^z.2.1.val)]
   exact(p1.shift z.2.1.val).raise (Nat.add_le_add_left d1 _)
  have u:=(p2.mul (pu.pow z.1.val)).mul (pv.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=k+m*D+n*S.U.natDegree:=by
  have d1:z.2.1.val<=k:=by have:=z.2.1.isLt;omega
  have d2:z.2.2.val<=m:=by have:=z.2.2.isLt;omega
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc]
  refine Nat.add_le_add ?_ ?_
  ·apply natDegree_mul_le.trans
   rw[natDegree_X_pow,natDegree_pow,show h.natDegree=D from hd]
   exact Nat.add_le_add d1 (Nat.mul_le_mul_right D d2)
  ·rw[natDegree_pow,natDegree_pow]
   apply le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ dv))
   rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have inj (w:Fin (n+1)×I->F)(ne:w≠0):(∑ z,C (w z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (w (j,i))*xy Polynomial.X h (2^a) (2^b) i
  have red (j:Fin (n+1))(e:v∣W j):∀i,w (j,i)=0:=by
   unfold v at e
   rw[f.len] at e
   exact lXF η ha hb cert T ht ep (fun i=>w (j,i)) e
  have pass (j)(d:v∣W j):W j=0:=by
   unfold W
   simp only[red j d,map_zero,zero_mul,Finset.sum_const_zero]
  intro zero
  have u:(∑j:Fin (n+1),W j*S.U^j.val*v^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  have z:=b2b (pow_ne_zero S.ℓ f.en) f.redU.symm n W pass u
  apply ne
  funext ⟨j,i⟩
  exact red j (by rw[z];exact dvd_zero _) i
 have nc:(m*c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only [I,Fintype.card_prod,Fintype.card_fin,ek,em] using count
 obtain⟨g,gn,dg,w⟩:=atq S R m (n*S.ℓ) (m*c+k) r _ pk top inj (by rwa [f.len]) nc
 exact⟨r,pos,g,gn,dg.trans_lt high,w⟩
private def cert64:uk4.aSI 6 2 FY:=
 ⟨[iU 16159883573197050522,iU 2523204786373641144],
  [iU 2822645208414217044,iU 15326909119535608888],by decide,by decide,by decide+kernel,by decide+kernel⟩
variable (η:BF64 →+* F)
local notation "Hi" => linear η FY
local notation "Lo" => linear η Ih
private theorem m6R(f:Frame S 256 8192 (Hi) (Lo) p)
 (a:F) (c:ℕ) (ec:S.e.natDegree<=c)
 (cc:(p+C a*(Polynomial.X^16*S.e)).natDegree<=c):
 ∃T:F[X],T.natDegree<=16/\GQ S 1 0 c 1/\GQ S 1 0 c (Hi+T):=by
 let T:=C a*(Polynomial.X:F[X])^16
 let H:=Hi+T
 let q:=p+C a*(Polynomial.X^16*S.e)
 have Hh:agF H:=by
  intro R _ _ σ x y
  unfold H T
  simp only[eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,f.high R σ x y]
  rw[show 16=2^4 by decide,add_pow_char_pow _ _ 2];ring
 have He:S.J=H*S.e+q:=by
  unfold H q T
  rw[f.ej]
  linear_combination -CharTwo.add_self_eq_zero (C a*(Polynomial.X^16*S.e))
 refine⟨T,(natDegree_C_mul_le _ _).trans (by rw[natDegree_X_pow]),?_,?_⟩
 ·refine⟨OX S.e,(aev S.e).trans ec,?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 refine⟨OX S.e*C H-OX q,?_,?_⟩
 ·exact(natDegree_sub_le _ _).trans (max_le ((natDegree_mul_C_le _ _).trans ((aev _).trans ec)) ((aev q).trans cc))
 intro R _ _ σ x y nil hJ hU he
 rw[He,eval₂_add,eval₂_mul] at hJ
 simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
 change S.e.eval₂ σ x*(H.eval₂ σ (x+y))=_
 rw[Hh R σ x y]
 linear_combination hJ

theorem peak64(f:Frame S 256 8192 (Hi) (Lo) p)(pd:p.natDegree=S.e.natDegree+16)
 (small:0<S.e.natDegree)(EV:S.e.natDegree<=8):Pb S (23*S.U.natDegree/50):=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have dy:S.U.natDegree=256*S.e.natDegree+4096:=by omega
 have hd:(Hi).natDegree=8192:=Kt η FY 13 unA.1 unA.2
 have ld:(Lo).natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
 have sp:=ueW η FY
 obtain⟨a,tail⟩:=btP f.en pd (by decide)
 by_cases lo:(p+C a*(Polynomial.X^16*S.e)).natDegree<=16
 ·obtain⟨T,ht,e0,e1⟩:=m6R η f a 16 (by omega) lo
  have hd':(Hi+T).natDegree=8192:=by rw[natDegree_add_eq_left_of_natDegree_lt (by omega),hd]
  exact iG3 η rfl rfl cert64 T ht f hd' small 3 63 16 111 255 _ (by decide) (by decide) e0 e1 (by decide) (by decide) (by omega) (by decide)
 by_cases e12:(p+C a*(Polynomial.X^16*S.e)).natDegree=S.e.natDegree+12
 ·have build (c n r:ℕ) (u:abG S 1 0 c 0 8192) (rp:0<r) (rl:r<=S.ℓ)
    (h:n*8192+(256*S.e.natDegree+4096)+(512*S.e.natDegree+6144)+2047<(23*S.U.natDegree/50+1)*r)
    (k:(n*c+24+2048)*r<(n+1)*2*2*2048):Pb S (23*S.U.natDegree/50):=by
   obtain⟨_,v⟩:=aDU f hd 16 24 pd (by decide) (by omega)
   have w:abG S 1 512 24 (512*S.e.natDegree) (512*12):=
    bxN (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) e12 (by decide)
   have distinct:Function.Injective (fun t:Fin (n+1)×Fin (1+1)×Fin (1+1)×Fin (2047+1) =>
     t.1.val*8192+t.2.1.val*(256*16)+t.2.2.1.val*(512*12)+t.2.2.2.val):=by
    rintro⟨i,j,l,x⟩ ⟨i',j',l',x'⟩ eq
    change i.val*(4*2048)+j.val*(2*2048)+l.val*(3*2048)+x.val=
       i'.val*(4*2048)+j'.val*(2*2048)+l'.val*(3*2048)+x'.val at eq
    simp only [<-mul_assoc,<-add_mul] at eq
    have ex:=congrArg (fun b:ℕ=>b%2048) eq
    rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at ex
    rw[ex] at eq
    replace eq:=Nat.eq_of_mul_eq_mul_right (show 0<2048 by decide) (Nat.add_right_cancel eq)
    have el:l.val=l'.val:=by
     have hl:l.val=0\/l.val=1:=by omega
     have hl':l'.val=0\/l'.val=1:=by omega
     rcases hl with h|h<;>rcases hl' with h'|h'<;>omega
    have ej:j.val=j'.val:=by omega
    have ei:i.val=i'.val:=by omega
    rw[Fin.ext ei,Fin.ext ej,Fin.ext el,Fin.ext ex]
   exact FU u v w n 1 1 2047 r _ rp rl distinct (by simpa using h) (by simpa [Nat.add_assoc] using k)
  by_cases sm:S.e.natDegree<=5
  ·obtain⟨T,ht,e0,e1⟩:=m6R η f a 17 (by omega) (by omega)
   have hd':(Hi+T).natDegree=8192:=by rw[natDegree_add_eq_left_of_natDegree_lt (by omega),hd]
   have u:abG S 1 0 17 0 8192:=⟨⟨1,one_ne_zero,natDegree_one,e0⟩,⟨Hi+T,by intro z;rw[z,natDegree_zero] at hd';omega,hd',e1⟩⟩
   exact build 17 10 40 u (by decide) (by rw[f.len];decide) (by omega) (by decide)
  obtain⟨u,_⟩:=aDU f hd 16 24 pd (by decide) (by omega)
  exact build 24 9 35 u (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have cc:p.natDegree<=64:=by omega
 obtain⟨_,u⟩:=aDU f hd 16 64 pd (by decide) cc
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^16*S.e)).natDegree by omega)
 have v:abG S 1 512 64 (512*S.e.natDegree) (512*r):=
   bxN (b:=1) f hd sp ld (by decide) (Or.inr rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 ·exact ad1 u v 65 7 511 256 _ 3 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases ev:4∣r
 ·omega
 exact ad1 u v 76 3 1023 256 _ 2 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
end
end ProximityPrize.SubmissionBinaryLower.DE.umB.proof81
end
section Pair75
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7900000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.DE.fQS
open Polynomial Fq uoI ujy
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
local notation "sw" => Bivariate.swap
private theorem L3(p:F[X][X])(i j:ℕ) :
 ((Bivariate.swap p).coeff i).coeff j=(p.coeff j).coeff i:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only[map_add,coeff_add,hp,hq]
 | monomial n p =>
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only[map_add,coeff_add,hp,hq]
  | monomial m c =>
   rw [Bivariate.swap_monomial_monomial]
   by_cases hi:m=i<;>by_cases hj:n=j<;>simp [coeff_monomial,Finsupp.single_apply, *]
variable {P Q:F[X][X]}{h e u:F[X]}{s d:ℕ}
private theorem H6(bd:(sw P).natDegree<=s)(i:ℕ) :
  (P.coeff i).natDegree<=s:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 rw [<-L3,coeff_eq_zero_of_natDegree_lt (bd.trans_lt hj),coeff_zero]
private theorem w3(a:(sw P).natDegree<=s)(b:(sw Q).natDegree<=d) :
  (sw (P*Q)).natDegree<=s+d:=by
 rw [map_mul]
 exact natDegree_mul_le.trans (Nat.add_le_add a b)
private theorem J6(a:(sw P).natDegree<=s)(b:(sw Q).natDegree<=s) :
  (sw (P+Q)).natDegree<=s:=by
 rw [map_add]
 exact(natDegree_add_le _ _).trans (max_le a b)
private theorem w8(nz:P≠0)(sep:(sw P).natDegree<h.natDegree) :
    P.eval h≠0/\(P.eval h).natDegree=P.leadingCoeff.natDegree+P.natDegree*h.natDegree:=by
  have hn:h≠0:=by intro z;rw[z,natDegree_zero] at sep;omega
  have ln:P.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr nz
  have Q0:=mul_ne_zero ln (pow_ne_zero P.natDegree hn)
  have top:=natDegree_mul ln (pow_ne_zero P.natDegree hn)
  rw[natDegree_pow] at top
  rw[eval_eq_sum_range' (Nat.lt_succ_self P.natDegree),Finset.sum_range_succ,coeff_natDegree]
  by_cases p0:P.natDegree=0
  ·simp only[p0,Finset.range_zero,Finset.sum_empty,zero_add] at top Q0 ⊢
   exact⟨Q0,top⟩
  have b:(∑ i∈Finset.range P.natDegree,P.coeff i*h^i).natDegree
       <= (sw P).natDegree+(P.natDegree-1)*h.natDegree:=by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have t:=Finset.mem_range.mp hi
    exact natDegree_mul_le.trans (Nat.add_le_add (H6 le_rfl i)
      (by rw[natDegree_pow];exact Nat.mul_le_mul_right _ (by omega)))
  have eq:=Nat.sub_add_cancel (show 1<=P.natDegree by omega)
  have t:=congrArg (· * h.natDegree) eq
  rw [Nat.add_mul,one_mul] at t
  have z:=natDegree_add_eq_right_of_natDegree_lt
    (b.trans_lt (show _ < (P.leadingCoeff*h^P.natDegree).natDegree by omega))
  exact⟨by intro jR;rw[jR,natDegree_zero] at z;omega,z.trans top⟩
private theorem p5(a:P∣Q)(b:Q≠0)(k:Q.natDegree<=s)(l:(sw Q).natDegree<=d) :
    P.natDegree<=s/\(sw P).natDegree<=d:=by
  refine⟨(natDegree_le_of_dvd a b).trans k,?_⟩
  exact(natDegree_le_of_dvd (map_dvd sw a) (fun z=>b (by
    have eq:=congrArg sw z
    simpa only [Bivariate.swap_swap_apply,map_zero] using eq))).trans l
private theorem Q2(A B C₀:F[X][X])(r:IsRelPrime P Q)
    (p:P≠0)(q:Q≠0)
    (f:A*P^2+B*P*Q+C₀*Q^2=0)
    (nz:A≠0\/B≠0\/C₀≠0)
    (a:A.natDegree<=2)(b:B.natDegree<=2)(c:C₀.natDegree<=2)
    (a':(sw A).natDegree<=s)(b':(sw B).natDegree<=s)(c':(sw C₀).natDegree<=s) :
    (P.natDegree<=2/\(sw P).natDegree<=s)/\(Q.natDegree<=2/\(sw Q).natDegree<=s):=by
  have pc:P∣C₀:=(r.pow_right (n:=2)).dvd_of_dvd_mul_right
    (show P∣C₀*Q^2 from ⟨-(A*P+B*Q),by linear_combination f⟩)
  have qa:Q∣A:=(r.symm.pow_right (n:=2)).dvd_of_dvd_mul_right
    (show Q∣A*P^2 from ⟨-(B*P+C₀*Q),by linear_combination f⟩)
  constructor
  · by_cases cn:C₀=0
    ·rw[cn,zero_mul,add_zero] at f
     have y:A*P+B*Q=0:=mul_right_cancel₀ p (by rw[zero_mul];linear_combination f)
     have bn:B≠0:=by
       intro z
       rw[z,zero_mul,add_zero] at y
       have az:=(mul_eq_zero.mp y).resolve_right p
       simp only[cn,z,az,ne_eq,not_true_eq_false,or_self] at nz
     exact p5 (r.dvd_of_dvd_mul_right (show P∣B*Q from ⟨-A,by linear_combination y⟩)) bn b b'
    exact p5 pc cn c c'
  by_cases an:A=0
  ·rw[an,zero_mul,zero_add] at f
   have y:B*P+C₀*Q=0:=mul_right_cancel₀ q (by rw[zero_mul];linear_combination f)
   have bn:B≠0:=by
     intro z
     rw[z,zero_mul,zero_add] at y
     have cz:=(mul_eq_zero.mp y).resolve_right q
     simp only[an,z,cz,ne_eq,not_true_eq_false,or_self] at nz
   exact p5 (r.symm.dvd_of_dvd_mul_right (show Q∣B*P from ⟨-C₀,by linear_combination y⟩)) bn b b'
  exact p5 qa an a a'
private theorem j9(bd:P.natDegree<=2) :
  P=C (P.coeff 2)*X^2+C (P.coeff 1)*X+C (P.coeff 0):=by
 have h:=P.as_sum_range_C_mul_X_pow' (show P.natDegree<3 by omega)
 simpa [Finset.sum_range_succ,add_comm,add_left_comm,add_assoc] using h
private theorem h5(p:P≠0)(q:Q≠0)(r:IsRelPrime P Q)
    (a b c A B D:F[X])(an:a≠0)
    (ep:P=C a*X^2+C b*X+C c)(eq:Q=C A*X^2+C B*X+C D)
    (dp:P.natDegree=2) :
    (a*B-A*b)*(b*D-B*c)≠(a*D-A*c)^2:=by
  intro det
  let M:=a*B-A*b
  let N:=a*D-A*c
  let R:=b*D-B*c
  have d:C M*C R=(C N)^2:=by rw[<-map_mul,<-map_pow];exact congrArg C det
  have L9:C M*X+C N=C a*Q-C A*P:=by
    rw[ep,eq]
    simp only[M,N,map_sub,map_mul]
    ring
  have aux:C N*X+C R=(C a*X+C b)*Q-(C A*X+C B)*P:=by
    rw[ep,eq]
    simp only[N,R,map_sub,map_mul]
    ring
  have p6 : ∀ z75:F[X][X],z75.natDegree<=1->P∣z75*Q->z75=0:=by
    intro z75 lo d75
    apply Classical.byContradiction
    intro zn
    have hi:=natDegree_le_of_dvd (r.dvd_of_dvd_mul_right d75) zn
    omega
  have mn:M≠0:=by
    intro t
    rw[t,map_zero,zero_mul] at d
    have nz:=eq_zero_of_pow_eq_zero d.symm
    rw[t,map_zero,zero_mul,nz,zero_add] at L9
    have ca:=p6 (C a) (by rw[natDegree_C];omega)
      ⟨C A,by linear_combination -L9⟩
    exact C_ne_zero.mpr an ca
  let U:F[X][X]:=C M*(C a*X+C b)-C N*C a
  let V:F[X][X]:=C M*(C A*X+C B)-C N*C A
  have z:U=0:=by
    refine p6 U ?_ ⟨V,?_⟩
    ·unfold U
     exact(natDegree_sub_le _ _).trans (max_le
       (natDegree_mul_le.trans (by rw[natDegree_C,zero_add];exact
         (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by rw[natDegree_C,natDegree_X])) (by rw[natDegree_C];omega))))
       (natDegree_mul_le.trans (by rw[natDegree_C,natDegree_C];omega)))
    ·unfold U V
     linear_combination d-C M*aux+C N*L9
  have val:=congrArg (fun v:F[X][X]=>v.coeff 1) z
  simp only[U,mul_add,<-mul_assoc,<-map_mul,coeff_sub,coeff_add,coeff_mul_X,coeff_zero,
    coeff_C,one_ne_zero,ite_false,ite_true,add_zero,sub_zero] at val
  exact mul_ne_zero mn an val
private theorem S7(p:P≠0)(q:Q≠0)(r:IsRelPrime P Q)
    (dp:P.natDegree<=2)(dq:Q.natDegree<=2)
    (ds:(sw P).natDegree<=s)(dt:(sw Q).natDegree<=s)
    (sep:s<h.natDegree)
    (cp:IsCoprime u e)(un:u≠0)(en:e≠0)
    (top:e.natDegree<=u.natDegree)
    (H0:h.natDegree+s<u.natDegree)(H1:u.natDegree+3*s<2*h.natDegree)
    (rel:P.eval h*e=Q.eval h*u):False:=by
  obtain⟨pn,hp⟩:=w8 p (ds.trans_lt sep)
  obtain⟨qn,hq⟩:=w8 q (dt.trans_lt sep)
  have dv:u∣P.eval h:=cp.dvd_of_dvd_mul_right ⟨Q.eval h,by rw[rel,mul_comm]⟩
  obtain⟨w,hw⟩:=dv
  have wn:w≠0:=by intro z;rw[z,mul_zero] at hw;contradiction
  have hw':Q.eval h=e*w:=by
    apply mul_right_cancel₀ un
    rw[<-rel,hw];ring
  rw[hw,natDegree_mul un wn] at hp
  rw[hw',natDegree_mul en wn] at hq
  have hp':P.leadingCoeff.natDegree<=s:=by rw[leadingCoeff];exact H6 ds _
  have dp2:P.natDegree=2:=by
    by_contra hx
    have t:=Nat.mul_le_mul_right h.natDegree (show P.natDegree<=1 by omega)
    omega
  rw[dp2] at hp
  let a:=P.coeff 2
  let b:=P.coeff 1
  let c:=P.coeff 0
  let A:=Q.coeff 2
  let B:=Q.coeff 1
  let D:=Q.coeff 0
  have ale:a=P.leadingCoeff:=by rw[leadingCoeff,dp2]
  have an:a≠0:=ale.symm ▸ leadingCoeff_ne_zero.mpr p
  have Q0:A.natDegree<=a.natDegree:=by
    rw[ale]
    by_cases d:Q.natDegree=2
    ·have eA:A=Q.leadingCoeff:=by rw[leadingCoeff,d]
     rw[eA];rw[d] at hq;omega
    have z:A=0:=coeff_eq_zero_of_natDegree_lt (by omega)
    rw[z,natDegree_zero];omega
  have db:b.natDegree<=s:=H6 ds _
  have dc:c.natDegree<=s:=H6 ds _
  have dB:B.natDegree<=s:=H6 dt _
  have dD:D.natDegree<=s:=H6 dt _
  have ep:P=C a*X^2+C b*X+C c:=j9 dp
  have eq:Q=C A*X^2+C B*X+C D:=j9 dq
  rw[ep,eval_add,eval_add,eval_mul,eval_mul,eval_pow,eval_X,eval_C,eval_C,eval_C] at hw
  rw[eq,eval_add,eval_add,eval_mul,eval_mul,eval_pow,eval_X,eval_C,eval_C,eval_C] at hw'
  let M:=a*B-A*b
  let N:=a*D-A*c
  let R:=b*D-B*c
  have ne:M*R≠N^2:=h5 p q r _ _ _ _ _ _ an ep eq dp2
  have x:M*h+N=w*(a*e-A*u):=by
    unfold M N;linear_combination a*hw'-A*hw
  have y:N*h+R=w*((a*h+b)*e-(A*h+B)*u):=by
    unfold N R;linear_combination (a*h+b)*hw'-(A*h+B)*hw
  have div:w∣M*R-N^2:=⟨M*((a*h+b)*e-(A*h+B)*u)-N*(a*e-A*u),by linear_combination M*y-N*x⟩
  have D6:=natDegree_le_of_dvd div (sub_ne_zero.mpr ne)
  have dm:M.natDegree<=a.natDegree+s:=(natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have dn:N.natDegree<=a.natDegree+s:=(natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have dr:R.natDegree<=2*s:=(natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  rw[<-ale] at hp hp'
  have cap:(M*R-N^2).natDegree<=a.natDegree+3*s:=(natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega))
  omega
theorem en4{A B D:F[X][X]}(cp:IsCoprime u e)(un:u≠0)(en:e≠0)
  (top:e.natDegree<=u.natDegree)
  (H0:h.natDegree+s<u.natDegree)(H1:u.natDegree+3*s<2*h.natDegree)
  (width:s+2*d<h.natDegree)
  (capP:(sw P).natDegree<=d)(capQ:(sw Q).natDegree<=d)
  (sh:P≠0\/Q≠0)(rl:P.eval h*e=Q.eval h*u)
  (a:A.natDegree<=2)(b:B.natDegree<=2)(c:D.natDegree<=2)
  (a':(sw A).natDegree<=s)(b':(sw B).natDegree<=s)(c':(sw D).natDegree<=s)
  (nz:A≠0\/B≠0\/D≠0)
  (f:A.eval h*u^2+B.eval h*u*e+D.eval h*e^2=0):False:=by
 have pn:P≠0:=by
  intro z
  have qn:=sh.resolve_left (not_not.mpr z)
  have q0:=(w8 (h:=h) qn (capQ.trans_lt (by omega))).1
  rw[z,eval_zero,zero_mul] at rl
  exact mul_ne_zero q0 un rl.symm
 have hp:=(w8 (h:=h) pn (capP.trans_lt (by omega))).1
 have qn:Q≠0:=by
  intro z
  rw[z,eval_zero,zero_mul] at rl
  exact mul_ne_zero hp en rl
 obtain⟨p,q,ep,eq,XA⟩:=extract_gcd P Q
 have rel:IsRelPrime p q:=gcd_isUnit_iff_isRelPrime.mp XA
 have np:p≠0:=by intro z;rw[z,mul_zero] at ep;contradiction
 have nq:q≠0:=by intro z;rw[z,mul_zero] at eq;contradiction
 have cp':(sw p).natDegree<=d:=(p5 (show p∣P from ⟨gcd P Q,by exact ep.trans (mul_comm _ _)⟩) pn le_rfl capP).2
 have cq':(sw q).natDegree<=d:=(p5 (show q∣Q from ⟨gcd P Q,by exact eq.trans (mul_comm _ _)⟩) qn le_rfl capQ).2
 have g:(gcd P Q).eval h≠0:=by
  intro z
  apply hp
  exact(congrArg (fun v:F[X][X]=>v.eval h) ep).trans (by simp only[eval_mul,z,zero_mul])
 have lin:p.eval h*e=q.eval h*u:=by
  apply mul_left_cancel₀ g
  have k₁:P.eval h=(gcd P Q).eval h*p.eval h:=
   (congrArg (fun v:F[X][X]=>v.eval h) ep).trans (by rw[eval_mul])
  have k₂:Q.eval h=(gcd P Q).eval h*q.eval h:=
   (congrArg (fun v:F[X][X]=>v.eval h) eq).trans (by rw[eval_mul])
  rw[k₁,k₂] at rl
  simp only[mul_assoc] at rl
  exact rl
 have tr:A*p^2+B*p*q+D*q^2=0:=by
  by_contra ht
  have sz:(sw (A*p^2+B*p*q+D*q^2)).natDegree<h.natDegree:=by
   simp only[pow_two,mul_assoc]
   refine lt_of_le_of_lt ?_ (show s+(d+d)<h.natDegree by omega)
   exact J6 (J6 (w3 a' (w3 cp' cp')) (w3 b' (w3 cp' cq')))
    (w3 c' (w3 cq' cq'))
  apply(w8 (h:=h) ht sz).1
  simp only[eval_add,eval_mul,eval_pow]
  apply mul_right_cancel₀ (pow_ne_zero 2 en)
  rw[zero_mul]
  linear_combination q.eval h^2*f +
   (A.eval h*(p.eval h*e+q.eval h*u)+B.eval h*q.eval h*e)*lin
 obtain⟨⟨d₁,x₁⟩,⟨d₂,x₂⟩⟩:=Q2 A B D rel np nq tr nz a b c a' b' c'
 exact S7 np nq rel d₁ d₂ x₁ x₂ (by omega) cp un en top H0 H1 lin
variable {S:Source F}{l p:F[X]}{m n k:ℕ}
private def p9(w:Fin (m+1)->Fin (k+1)->F):F[X][X] :=
 ∑ i,C (row (w i))*X^i.val
private theorem J5(w:Fin (m+1)->Fin (k+1)->F) :
    (p9 w).natDegree<=m/\(sw (p9 w)).natDegree<=k:=by
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact(natDegree_C_mul_le _ _).trans (by rw[natDegree_X_pow];omega)
  simp only[p9,map_sum,map_mul,map_pow,Bivariate.swap_C,Bivariate.swap_Y]
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (by
    rw[natDegree_pow,natDegree_C,mul_zero,add_zero]
    exact natDegree_map_le.trans (arF _))
private theorem L1(w:Fin (m+1)->Fin (k+1)->F)
  (z:p9 w=0)(i:Fin (m+1))(t:Fin (k+1)):w i t=0:=by
 apply row_zero (w i) _ t
 have eq:=congrArg (fun v:F[X][X]=>v.coeff i.val) z
 simpa only[p9,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj,Finset.sum_ite_eq,Finset.sum_ite_eq',
  Finset.mem_univ,ite_true,coeff_zero] using eq
private theorem j8{P D c r:ℕ}(f:Frame S P D h l p)
    (dh:h.natDegree=D)(dhp:0<D)(dc:max S.e.natDegree p.natDegree<=c)
    (rp:0<r)(le:r<=P)(count:(m*c+k+1)*r<(m+1)*(n+1)*(k+1))
    (jR:¬ Pb S ((m*D+n*S.U.natDegree+k)/r)) :
    ∃ A:Fin (n+1)->F[X][X],
      (∀ j,(A j).natDegree<=m/\(sw (A j)).natDegree<=k) /\
      (∃ j,A j≠0) /\
      (∑ j,(A j).eval h*S.U^j.val*(S.e^S.ℓ)^(n-j.val))=0:=by
  have ax:=f.u4e dh dhp c dc
  obtain⟨_,_,pu,pv⟩:=f.pack le_rfl
  let B (z:Fin (n+1)×Fin (m+1)×Fin (k+1)):F[X] :=
    h^z.2.1.val*S.U^z.1.val*(S.e^S.ℓ)^(n-z.1.val)*X^z.2.2.val
  have pk (z):GQ S m (n*S.ℓ) (m*c+k) (B z):=by
    have a:GQ S m 0 (m*c) (h^z.2.1.val):=by
      have q:=(ax.1.pow (m-z.2.1.val)).mul (ax.2.pow z.2.1.val)
      have t:z.2.1.val<=m:=by omega
      rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
        <-add_mul,Nat.sub_add_cancel t] at q
      exact q
    have b:GQ S 0 (n*S.ℓ) 0 (S.U^z.1.val*(S.e^S.ℓ)^(n-z.1.val)):=by
      have q:=(pu.pow z.1.val).mul (pv.pow (n-z.1.val))
      rw[mul_zero,mul_zero,zero_add,<-add_mul,show z.1.val+(n-z.1.val)=n by omega] at q
      exact q
    simpa only [B,add_zero,zero_add,<-mul_assoc] using ((a.mul b).shift z.2.2.val).raise
      (c':=m*c+k) (by omega)
  have deg (z):(B z).natDegree<=m*D+n*S.U.natDegree+k:=by
    have d₁:(h^z.2.1.val).natDegree<=m*D:=by
      rw[natDegree_pow,dh];exact Nat.mul_le_mul_right _ (by omega)
    have d₂:(S.U^z.1.val*(S.e^S.ℓ)^(n-z.1.val)).natDegree<=n*S.U.natDegree:=by
      apply natDegree_mul_le.trans
      rw[natDegree_pow,natDegree_pow,natDegree_pow,f.len]
      apply(Nat.add_le_add_left (Nat.mul_le_mul_left _ (show P*S.e.natDegree<=S.U.natDegree by
        have ht:=f.top;omega)) _).trans
      rw[<-add_mul,show z.1.val+(n-z.1.val)=n by omega]
    unfold B
    rw[mul_assoc (h^z.2.1.val) (S.U^z.1.val)]
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add d₁ d₂))
      (by rw[natDegree_X_pow];omega))
  have Q8:¬∀ (w:Fin (n+1)×Fin (m+1)×Fin (k+1)->F),w≠0 ->
      (∑ z,C (w z)*B z)≠0:=by
    intro good
    have ct:(m*c+k+1)*r<Fintype.card (Fin (n+1)×Fin (m+1)×Fin (k+1)):=by
      simp only[Fintype.card_prod,Fintype.card_fin]
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using count
    obtain⟨Q,qn,qd,jS⟩:=atq S B m (n*S.ℓ) (m*c+k) r _ pk deg good
      (by rwa[f.len]) ct
    apply jR
    refine⟨r,rp,Q,qn,?_,jS⟩
    rw[Nat.mul_comm _ r]
    exact lt_of_le_of_lt qd (Nat.lt_mul_div_succ _ rp)
  push Not at Q8
  obtain⟨w,nz,van⟩:=Q8
  let A (j:Fin (n+1)):=p9 (m:=m) (k:=k) (fun i t=>w (j,i,t))
  refine⟨A,fun _=>J5 _,?_,?_⟩
  ·by_contra! zero
   apply nz
   funext ⟨j,i,t⟩
   exact L1 _ (zero j) i t
  rw[<-van,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only[A,p9,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Fintype.sum_prod_type,
    Finset.sum_mul,row]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  unfold B
  ring
theorem iNR{P D c m r t:ℕ}(f:Frame S P D h l p)
    (dh:h.natDegree=D)(dhp:0<D)(dc:max S.e.natDegree p.natDegree<=c)
    (rp:0<r)(le:r<=P)(count:(m*c+d+1)*r<(m+1)*2*(d+1))
    (tp:0<t)(le':t<=P)(count':(2*c+s+1)*t<3*3*(s+1))
    (H0:D+s<S.U.natDegree)(H1:S.U.natDegree+3*s<2*D)(width:s+2*d<D) :
    Pb S ((2*D+2*S.U.natDegree+s)/t)\/Pb S ((m*D+S.U.natDegree+d)/r):=by
  by_contra! contra
  obtain⟨a,da,⟨i,ai⟩,ha⟩:=j8 (m:=2) (n:=2) (k:=s) f dh dhp dc tp le' count' contra.1
  obtain⟨b,db,⟨j,bj⟩,hb⟩:=j8 (m:=m) (n:=1) (k:=d) f dh dhp dc rp le count
    (by simpa only [one_mul] using contra.2)
  have top:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by
    rw[natDegree_pow,f.len];have ht:=f.top;omega
  have lin:(-b 0).eval h*S.e^S.ℓ=(b 1).eval h*S.U:=by
    rw[Fin.sum_univ_two] at hb
    simp only[Fin.val_zero,Fin.val_one,Nat.sub_zero,Nat.sub_self,pow_one,pow_zero,mul_one] at hb
    rw[eval_neg]
    linear_combination -hb
  refine en4 (s:=s) (d:=d) (A:=a 2) (B:=a 1) (D:=a 0) f.redU f.un (pow_ne_zero _ f.en)
    top (by omega) (by omega) (by omega) (by rw[map_neg,natDegree_neg];exact(db 0).2)
    (db 1).2 ?_ lin (da 2).1 (da 1).1 (da 0).1 (da 2).2 (da 1).2 (da 0).2 ?_ ?_
  ·fin_cases j
   ·left;exact neg_ne_zero.mpr bj
   ·right;exact bj
  ·fin_cases i
   ·exact Or.inr (Or.inr ai)
   ·exact Or.inr (Or.inl ai)
   ·exact Or.inl ai
  rw[Fin.sum_univ_three] at ha
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,Nat.sub_self,
    show (2:ℕ)-1=1 by decide,pow_one,pow_zero,mul_one] at ha
  linear_combination ha
end
end ProximityPrize.SubmissionBinaryLower.DE.fQS
end Pair75
section UnitJClose53
set_option maxHeartbeats 2700000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq
open Polynomial
open scoped Classical BigOperators
noncomputable section
open ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
theorem fk9(G U:K[X])(GA:Finset L):Sw G U GA<=(U.natDegree:ℤ):=by
 unfold Sw
 apply le_trans (b:=∑ x∈GA,(((U.map jK).rootMultiplicity x):ℤ))
 ·apply Finset.sum_le_sum
  intro x _
  rw[LD,LD]
  split<;>omega
 exact_mod_cast (sum_rootMultiplicity_le_natDegree (W:=U.map jK) GA).trans natDegree_map_le
private theorem j3(J U:K[X])(j:ℕ)(jn:J≠0)(ys:U.Separable)
  (GA:Finset L):Sw (J^(2^j)) U GA<=(J.natDegree:ℤ):=by
 unfold Sw
 apply le_trans (b:=∑ x∈GA,(((J.map jK).rootMultiplicity x):ℤ))
 ·apply Finset.sum_le_sum
  intro x _
  rw[LD,LD]
  split
  ·next pos =>
    have pos':0<((J^(2^j)).map jK).rootMultiplicity x:=by omega
    have jn':J.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr jn
    have hr:(((J^(2^j)).map jK).eval x)=0 :=
     (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr
      (pow_ne_zero _ jn))).mp pos'
    rw[Polynomial.map_pow,eval_pow] at hr
    have jz:(J.map jK).eval x=0:=by
     by_contra ne
     exact(pow_ne_zero _ ne) hr
    have jp:0<(J.map jK).rootMultiplicity x:=(rootMultiplicity_pos jn').mpr jz
    have yp:=rootMultiplicity_le_one_of_separable (ys.map (f:=jK)) x
    omega
  omega
 exact_mod_cast (sum_rootMultiplicity_le_natDegree (W:=J.map jK) GA).trans natDegree_map_le
structure bGN (H z y m:ℤ):Prop where
 wide64High:H=64->y<=18432\/19712<=y\/y<=4*z+8192\/4*z+16128<=y\/3*m+352<=y
 gap48:H=64->y<=4*z+12287\/4*z+12289<=y\/y<=12799\/16384<=y\/3*m<=y+500
 lowg:H=64->y<=4*z+127\/4*z+129<=y\/1920*m<=1572864+448*y+45*z
 v813:H=32->y<=21503\/33792<=y\/y<=4*z+1023\/4*z+16384<=y\/1000*m+4050000<=530*y\/(4*z+1152<=y/\704*m<=2097152+203*y)\/(y=4*z+8192/\13*m<=122879+y)
 v812:H=16->65536<=y\/y<=4499\/4096*m<=2097152+2131*y
 v87:H=64->y<=12799\/13568<=y\/4*z+4096<=y\/100*m<=32*y
 r83s192:H=32->y<=4*z+24448\/4*z+24704<=y\/32768<=y\/127*m<=40959+44*y
 r83s9:H=128->y<=4*z+4096\/4*z+5120<=y\/12800<=y\/510*m<=33279+77*y
 r83s10:H=128->y<=4*z+4608\/4*z+5632<=y\/12800<=y\/489*m<=17407+106*y
 r83s11:H=128->y<=4*z+5120\/4*z+6144<=y\/12800<=y\/509*m<=41471+67*y
 r83s13:H=128->y<=4*z+6144\/4*z+7168<=y\/12800<=y\/507*m<=49663+60*y
 r83s14:H=128->y<=4*z+6656\/4*z+7680<=y\/12800<=y\/497*m<=25599+80*y
 r83s15:H=128->y<=4*z+7168\/4*z+8192<=y\/12800<=y\/507*m<=57855+55*y
 v83k5:H=128->y<=2304\/3072<=y\/(z<=0/\y<=2560/\m<=560)\/(128<=z/\511*m<=28735+98*y)
 r81mid64:H=64->y<=4*z+4095\/4*z+4097<=y\/y<=4096\/6145<=y\/50*m<=23*y
 r81x1024x159:H=32->y<=4*z+1023\/4*z+1025<=y\/20480<=y\/64*m<=132095+15*y
 r81x1024x199:H=32->y<=4*z+1023\/4*z+1025<=y\/25600<=y\/58*m<=148479+15*y
 r81x2048x159:H=32->y<=4*z+2047\/4*z+2049<=y\/20480<=y\/47*m<=149503+7*y
 u81a:H=128->4*z+2048<=y\/16384<=y\/98*m<=90000+15*y\/49*m<=74751+3*y
 u81b:H=128->4*z+2048<=y\/13312<=y\/112*m<=78079+15*y\/58*m<=87039+3*y
 mid64x79:H=64->y<=4*z+4096\/8192<=y\/10*m<=4*y+1500\/(4*z+6144<=y/\44*m<=100351+3*y)
 quadGap128x79:H=128->4*z+2048<=y\/8448<=y\/59*m<=74751+3*y
 wide64x79:H=64->y<=4*z+8192\/4*z+16128<=y\/y<=10752\/18688<=y\/3*m<=y\/(y<=4*z+12288/\4*z+12288<=y/\y<=15872/\19*m<=86015+y)
 pair128x79:H=128->y<=4*z+0\/4*z+512<=y\/8448<=y\/152*m<=86271+15*y
 pair32x79:H=32->y<=4*z+960\/4*z+1088<=y\/19520<=y\/68*m<=148479+15*y
 topDiv79:2048<=H->(2048:ℤ)∣H
 rect64x79:H=64->y<=4*z+2047\/4*z+2049<=y\/12544<=y\/38*m<=83967+3*y\/(8448<=y/\38*m<=92159+3*y)
 cube6144x79:H=128->y<=5888\/6400<=y\/128<=z\/m<=1298
 zero128x79:H=128->y<=2816\/4352<=y\/128<=z\/(m<=570/\y<=3072/\3072<=y/\z<=0)\/(m<=596/\y<=3584/\3584<=y/\z<=0)\/(m<=1084/\y<=4096/\4096<=y/\z<=0)
 uv79x128:H=128->∀k:ℕ,0<k->((z<=0/\y<=↑(512*k))\/↑(512*(k+1))<=y\/511*m<=28735+↑(63+7*k)*y)/\((y<=↑(512*k)/\z<=↑(128*(k-1)))\/↑(512*(k+1))<=y\/(↑(128*k)<=z/\↑(512*k+256)<=y/\y<=↑(512*k+256)))
 uv79x256:H=256->∀k:ℕ,0<k->((z<=0/\y<=↑(1024*k))\/↑(1024*(k+1))<=y\/1023*m<=30783+↑(63+15*k)*y)/\((y<=↑(1024*k)/\z<=↑(256*(k-1)))\/↑(1024*(k+1))<=y\/(↑(256*k)<=z/\↑(1024*k+512)<=y/\y<=↑(1024*k+512)))
 uv79x512:H=512->∀k:ℕ,0<k->(z<=0/\y<=↑(2048*k))\/↑(2048*(k+1))<=y\/2047*m<=31807+↑(63+31*k)*y
 contour32x77:H=32->y<=16384\/28672<=y\/64*m<=262144+17*y\/1152*m<=6971392+173*y\/(23296<=y/\7*m<=49151+y)\/(y=4*z+16384/\m+15360<=y)\/(y=4*z+24576/\9*m<=73727+y)\/(y=4*z+8192/\y<=23167/\1408*m<=10091520+183*y)\/(y=4*z+8192/\23168<=y/\1152*m<=8130560+164*y)
 aSX:H=32->y<=16384\/28672<=y\/64*m<=262144+17*y\/4*z+8192<=y
 mid128x77:H=128->y<=6144\/8192<=y\/2*m+2480<=y
 half1024x77:H=1024->y<=3072\/4096<y\/m<=128
 cTQ:H=32->y<=21119\/29184<=y\/4*z+32768<=y\/64*m<=262144+17*y\/(y=4*z+8192/\9*m<=73727+y)\/(y=4*z+24576/\9*m<=73727+y)\/(y=4*z+16384/\m+15360<=y)\/(y=4*z+16384/\24*m+2049<=11*y)\/(y=4*z+16384/\7*m<=49151+y)
 cTR:H=32->y<=21119\/31744<=y\/4*z+32768<=y\/64*m<=262144+17*y\/(y=4*z+8192/\7*m<=57343+y)\/(y=4*z+24576/\7*m<=57343+y)\/(y=4*z+16384/\m+15360<=y)\/(y=4*z+16384/\24*m+2049<=11*y)\/(y=4*z+16384/\7*m<=49151+y)
 cTC:H=128->y<=6144\/7680<=y\/y<=4*z+4096\/4*z+5120<=y\/m<=1899
 cdQ:H=32->y<=21119\/31744<=y\/4*z+8192<=y\/64*m<=262144+17*y
 twin32:H=32->y<=18688\/23936<=y\/64*m<=262144+17*y\/1152*m<=8388608+164*y
 epp:H=64->4*z+16384<=y\/1408*m<=2097152+395*y\/((y=4*z+4096\/y=4*z+8192)/\12288<=y/\1792*m<=6291456+277*y)\/(16128<y/\y=4*z+8192)
 epo:H=32->4*z+4096<=y\/704*m<=2097152+203*y\/(y=4*z+1024/\(32768<y\/896*m<=6291456+149*y))\/y=4*z+2048\/(z=0/\(y=512\/y=1024))
 cti:H=256->(z=0\/1536<y\/m<=148)/\(z=0\/2560<y\/1023*m<=30783+93*y)/\(z=0\/3584<y\/1023*m<=30783+108*y)/\(z=0\/4608<y\/1023*m<=30783+123*y)
 direct:m<=y
 fine2048:2048<=H->2048*m<=524288+z
 fine512:512<=H->512*m<=524288+z
 fine256:256<=H->256*m<=524288+z
 aao:128<=H->128*m<=524288+z
 band66:H=32->y<=5504\/7424<y\/(5568<=y/\640*m<=2097152+261*y)
 refined32x77:H=32->y<=7040\/(32768<=y/\(256*m<=36793+129*y/\(y<=12288\/256*m<=33826+129*y)))\/((256*m<=36793+129*y/\(y<=12288\/256*m<=33826+129*y))/\(20*m<=11*y/\(y<=15744\/128*m<=24576+65*y)))
 low6471:H=64->2304<y\/2*m<=y+8\/(768<=y/\256*m<=8768+129*y)
 refined64x76:H=64->y<=2304\/(32768<=y/\512*m<=18237+257*y)\/(512*m<=18237+257*y/\(20*m<=11*y/\(y<=9344\/25*m<=13*y)/\2432<=y/\256*m<=9258+132*y))
 rev32:H=32->18624<=y->19200<=y\/3*m<=16834+y
 p32:H=32->(64<=y/\y<=12736/\1152*m<=8388608+164*y)\/(12800<=y/\y<=14016/\896*m<=6291456+149*y)\/
  (14080<=y/\y<=15104/\640*m<=4194304+138*y)\/(15168<=y/\y<=15744/\384*m<=2097152+131*y)\/
  (15808<=y/\y<=18560/\3*m<=16819+y)\/18624<=y
 p64:H=64->(128<=y/\y<=3072)\/(3200<=y/\y<=9344/\256*m<=8319+164*y)\/
  (9472<=y/\y<=10880/\3*m<=8319+y)\/11008<=y
 p128:H=128->(256<=y/\y<=768/\m<=278/\(y=256->m<=1))\/(1024<=y/\y<=3840/\2*m+160<=y)\/
  (4096<=y/\y<=6144/\2*m+z<=y+120)\/6400<=y
 p256:H=256->(y=512/\m<=1)\/(y=1024/\m<=64)\/(y=1536/\m<=172)\/
  (2048<=y/\y<=2560/\m<=266)\/(3072<=y/\y<=3584/\m<=698)\/(4096<=y/\y<=4608/\m<=698)\/5120<=y
 p512:H=512->(y=1024/\m<=1)\/(y=2048/\m<=128)\/(y=3072/\m<=205)\/
  (y=4096/\2*m+z<=2048)\/5120<=y
 p1024:H=1024->(y=2048/\z=0/\m<=1)\/4096<=y
 pow:1024<H->2048<=H
 pair1671:H=16->(32767<=y\/320*m<=2097152+133*y/\(y<=17248\/576*m<=2097152+265*y))/\(13520<=y\/448*m<=2097152+199*y)
 joint16:H=16->31000<=y\/320*m<=2097152+133*y/\(y<=12032\/576*m<=2097152+265*y)
 bNb:H=32->y<=1408\/7104<=y\/(y=2048/\z=0)\/128*m<=17408+68*y
 medium68:H=32->y<=2432\/7040<y\/(2496<=y/\y<=7040/\4*m<=3*y)
 envelope64:H=64->y<=3072\/(y<=9344/\256*m<=9258+132*y)\/(9472<=y/\255*m<=12867+128*y)\/14336<=y
 fxV:H=128->y<=512\/(y=768/\z=128/\m<=161)\/(y=1024/\z<=128/\m<=210)\/(y=1280/\z=256/\m<=249)\/(y=1536/\z<=256/\m<=316)\/(y=1792/\z=384/\m<=350)\/(y=2048/\z<=384/\m<=550/\4*m+z<=2200)\/(2304<=y/\2*m+1370<=y/\(y<=3840\/2*m+1460<=y))\/7936<=y
 middle128:H=128->y<=6144\/8192<=y\/(6400<=y/\2*m+2000<=y)
 envelope128:H=128->(y=512->m<=64)/\(y<=768\/4096<=y\/512*m<=28735+148*y\/(z=0/\((y=1536/\m<=532)\/(y=2048/\m<=834)\/(y=2560/\m<=560)\/(y=3072/\m<=1048)\/(y=3584/\m<=596))))/\(y<=3840\/5*m<=2*y+400\/8704<=y)
 pole256x73:H=256->y<=5120->z=0\/1024*m<=30783+139*y
 eleven73:2048<=H->4096<=H\/(y=4096/\m<=1)\/8192<=y
 tight32x74:H=32->y<=20928\/32768<=y\/(7552*m<=2097152+3771*y/\(25088<=y\/640*m<=4194304+138*y))
 ctW:H=16->(65536<=y\/320*m<=2097152+133*y/\(y<=17248\/576*m<=2097152+265*y)) /\
  (17248<=y\/y<=4500\/4096*m<=2097152+2131*y) /\
  (65536<=y\/y<=17248\/1088*m<=2097152+529*y)
 quad76:H=64->((y<=9856\/17280<=y\/(5*m<=17054+y/\1280*m<=4194304+266*y)) /\
  (y<=12416\/14976<=y\/8*m<=17312+2*y\/((y=4*z+2048\/y=4*z+4096)/\7*m<=25794+y)\/y=4*z+8192)) /\
  (3840*m<=6291456+813*y\/(y=4*z+4096/\(y=4096\/8192<=y/\(3072*m<=4194304+786*y\/29184<=y)))\/(4*z+8192<=y/\(2816*m<=4194304+790*y\/(17408<=y/\(22016<=y\/4*z+16384<=y))))) /\
  (5888*m<=4194304+1838*y\/y<=2048\/(y=4*z+2048/\(6400<=y\/(y=6144/\m<=2790)))\/(y=4*z+4096/\(y<=5376\/5632<=y))\/(4352+4*z<=y/\(3840*m<=6291456+813*y\/16384+4*z<=y \/
   (y=4*z+8192/\(y<=9216\/15872<=y\/2816*m+105984<=4194304+790*y)))))
 triple64x73:H=64->3*m<=4550+y
 wedge73:H=128->y<=6144\/512*m<=28735+176*y\/8448<=y
 b1k:H=128->y<=4608\/12032<=y\/1000*m<=899376+246*y-276*z\/(10752<=y/\4*z+4096<=y)\/(10240<=y/\4*z+8192<=y)
 joint64:H=64->(y<=3072\/9344<y\/65280*m<=2097152+32868*y)/\(y<=8192\/9856<y\/4*m<=8496+y)/\(y<=8192\/12288<=y\/4*m<=8656+y)/\(y<=12287\/14976<y\/4*m<=8656+y\/((y=4*z+4096\/y=4*z+8192)/\7*m<=25731+y)\/(14080<y/\(y=4*z+2048\/y=4*z+4096)/\7*m<=25794+y)\/(14080<y/\y=4*z+8192))
 joint32:H=32->(y<=8832\/15744<y\/128*m<=18946+67*y)/\(y<9536\/32768<=y\/7552*m<=2097152+3771*y)/\(y<20608\/25408<y\/640*m<=4194304+138*y)
 joint64v2:H=64->(y<=8192\/12288<=y\/128*m<=262144+33*y)/\(y<=8192\/4*z+16384<=y\/128*m<=262144+33*y\/(y<=14080/\(y=4*z+4096\/y=4*z+8192)/\7*m<=25731+y)\/(14080<y/\y<=14976/\(y=4*z+2048\/y=4*z+4096)/\7*m<=25794+y)\/(14080<y/\(y=4*z+2048\/y=4*z+4096\/y=4*z+8192)))
 joint32v2:H=32->y<20608\/26239<y\/640*m<=4194304+138*y
 joint512v3:H=512->(y<=3072\/4096<y\/m<=267)/\(y<=3072\/4096<y\/0<z\/m<=256)
 joint128v3:H=128->(z=0\/4608<y\/512*m<=28735+127*y)/\(y<=4096\/4608<y\/512*m<=28735+127*y)/\(y<=4096\/5120<y\/512*m<=28735+134*y)/\(y<=4096\/5632<y\/512*m<=28735+141*y)/\(y<=4096\/6144<y\/m<=2080)/\(z=0\/6400<y\/512*m<=28735+148*y)
 joint64v3:H=64->y<=8192\/4*z+16384<=y\/128*m<=262144+33*y\/((y=4*z+4096\/y=4*z+8192)/\1792*m<=6291456+277*y)\/(16128<y/\y=4*z+8192)
 joint32v4:H=32->y<=16384\/32768<=y\/4*z+32768<=y\/(y<=21119/\1408*m<=10373120+183*y)\/(21120<=y/\100*m<=245000+37*y)\/(y=4*z+16384/\m<=y-15360)\/(y=4*z+1024/\896*m<=6291456+149*y)
theorem bGN.cdS{H z y m:ℤ}(a:bGN H z y m)(h:H=128) :
 y<=4608\/12032<=y\/1000*m<=899376+246*y-276*z\/(10240<=y/\4*z+4096<=y):=by
 rcases a.b1k h with h0|h1|h2|⟨h3,h4⟩|⟨h3,h4⟩
 ·exact .inl h0
 ·exact .inr (.inl h1)
 ·exact .inr (.inr (.inl h2))
 ·exact .inr (.inr (.inr ⟨by omega,h4⟩))
 ·exact .inr (.inr (.inr ⟨h3,by omega⟩))
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
theorem bGN.ftz{H z y m:ℤ}(w:bGN H z y m)(h:H=32):
 y<=7040\/32768<=y\/(20*m<=11*y/\(y<=15744\/128*m<=24576+65*y)):=by
 rcases w.refined32x77 h with low|high|⟨_,pair⟩
 ·exact .inl low
 ·exact .inr (.inl high.1)
 exact .inr (.inr pair)
private theorem y5(j i:ℕ)(h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem ilz(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^6))(ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  (y<=8192\/12288<=y\/128*m<=262144+33*y) /\
  (y<=8192\/4*z+16384<=y\/128*m<=262144+33*y \/
    (y<=14080/\(y=4*z+4096\/y=4*z+8192)/\7*m<=25731+y) \/
    (14080<y/\y<=14976/\(y=4*z+2048\/y=4*z+4096)/\7*m<=25794+y) \/
    (14080<y/\(y=4*z+2048\/y=4*z+4096\/y=4*z+8192))):=by
 intro U y z m
 obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num GA Ih FY 8192
  (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 obtain⟨M,w,a1,a2⟩:=Frame.iIP f
 have val:=bound _ w
 constructor
 ·clear a2;unfold y m;lia
 ·clear a1;unfold y z m;lia
theorem ilx(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<20608\/26239<y\/640*m<=4194304+138*y:=by
 intro U y m
 obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num GA Cz Kl 16384
  (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 by_cases lo:S.U.natDegree<20608
 ·left;unfold y;omega
 by_cases hi:26239<S.U.natDegree
 ·right;left;unfold y;omega
 right;right
 by_cases mid:S.U.natDegree<=25408
 ·have u:=f.witness (ei6.gcb emb f (by omega) mid)
  have pay:=bound _ u
  unfold y m;omega
 have u:=f.witness (ei6.iIW emb f (by omega) (by omega))
 have pay:=bound _ u
 unfold y m;omega
theorem isK(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^9))(ed:B.den=e^(2^9))
  (num:2^9*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  (y<=3072\/4096<y\/m<=267)/\(y<=3072\/4096<y\/0<z\/m<=256):=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 9 J e jn en gd ed num GA apf aoc 1024
  (by decide) (Kt emb apf 10 u4E.1 u4E.2) cxZ
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=512*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
 constructor
 ·by_cases out:S.U.natDegree<=3072\/4096<S.U.natDegree
  ·omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (uk4.fw5 emb f ep (by omega)))
   omega
  have v:=bound _ (f.witness (utN.ga8 emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.U.natDegree<=3072\/4096<S.U.natDegree\/0<S.e.natDegree
  ·omega
  have v:=bound _ (f.witness (utN.ga8 emb f (by omega) (by omega)))
  omega
theorem idu(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=2816\/4352<=y\/128<=z\/(m<=570/\y<=3072/\3072<=y/\z<=0)\/(m<=596/\y<=3584/\3584<=y/\z<=0)\/(m<=1084/\y<=4096/\4096<=y/\z<=0):=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases out:S.U.natDegree<=2816\/4352<=S.U.natDegree\/0<S.e.natDegree
 ·omega
 have ez:S.e.natDegree=0:=by omega
 have tri:S.U.natDegree=3072\/S.U.natDegree=3584\/S.U.natDegree=4096:=by omega
 rcases tri with h|h|h
 ·have v:=bound _ (f.witness (u1Z.hU3 emb f ez (by omega)))
  omega
 ·have v:=bound _ (f.witness (f.fxE ez (by omega)))
  omega
 ·have v:=bound _ (f.witness (ut4.fw9 emb f ez (by omega)))
  omega
theorem isL(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=5888\/6400<=y\/128<=z\/m<=1298:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases out:S.U.natDegree<=5888\/6400<=S.U.natDegree\/0<S.e.natDegree
 ·omega
 have v:=bound _ (f.witness (u1Z.iyG emb f (by omega) (by omega)))
 omega
theorem ihZ(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^6))(ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+2047\/4*z+2049<=y\/12544<=y\/38*m<=83967+3*y\/(8448<=y/\38*m<=92159+3*y):=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 6 J e jn en gd ed num GA Ih FY 8192
  (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
 by_cases out:S.U.natDegree≠256*S.e.natDegree+2048\/12544<=S.U.natDegree
 ·unfold y z;omega
 have pd:a.natDegree=S.e.natDegree+8:=by omega
 have hd:(linear emb FY).natDegree=8192:=Kt emb FY 13 unA.1 unA.2
 by_cases first:S.U.natDegree<=8192
 ·obtain⟨u,v⟩:=umB.aDU f hd 8 32 pd (by decide) (by omega)
  have jS:=umB.ad1 u v 10 3 2047 38 ((83967+3*S.U.natDegree)/38) 2 1
    rfl rfl ⟨0,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  have pay:=bound _ (f.witness jS)
  unfold y z m
  omega
 obtain⟨u,v⟩:=umB.aDU f hd 8 48 pd (by decide) (by omega)
 have jS:=umB.ad1 u v 11 3 2047 38 ((92159+3*S.U.natDegree)/38) 2 1
   rfl rfl ⟨0,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have pay:=bound _ (f.witness jS)
 unfold y z m
 omega
theorem idt(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+0\/4*z+512<=y\/8448<=y\/152*m<=86271+15*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases out:S.U.natDegree≠512*S.e.natDegree+256\/8448<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb Os).natDegree=4096:=Kt emb Os 12 aUk.1 aUk.2
 have hn:linear emb Os≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 16 (by omega)
 have u:abG S 1 0 16 0 4096:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have v:=(f.ae1 rfl (T:=256) (c:=32) (by omega) (by omega)).2
 have jS:=umB.ad1 u v 21 15 255 152 ((86271+15*S.U.natDegree)/152) 4 1
   rfl rfl ⟨0,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have pay:=bound _ (f.witness jS)
 unfold y z m
 omega
theorem jointr81x1024x159(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+1023\/4*z+1025<=y\/20480<=y\/64*m<=132095+15*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 5 J e jn en gd ed num GA Cz Kl 16384
  (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
 by_cases out:S.U.natDegree≠128*S.e.natDegree+1024\/20480<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
 have hn:linear emb Kl≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 159 (by omega)
 have u:abG S 1 0 159 0 16384:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have v:=(f.ae1 rfl (T:=1024) (c:=318) (by omega) (by omega)).2
 have jS:=umB.ad1 u v 8 15 1023 64 ((132095+15*S.U.natDegree)/64) 4 1
   rfl rfl ⟨0,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have pay:=bound _ (f.witness jS)
 unfold y z m
 omega
theorem jointr81x1024x199(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+1023\/4*z+1025<=y\/25600<=y\/58*m<=148479+15*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 5 J e jn en gd ed num GA Cz Kl 16384
  (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
 by_cases out:S.U.natDegree≠128*S.e.natDegree+1024\/25600<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
 have hn:linear emb Kl≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 199 (by omega)
 have u:abG S 1 0 199 0 16384:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have v:=(f.ae1 rfl (T:=1024) (c:=398) (by omega) (by omega)).2
 have jS:=umB.ad1 u v 9 15 1023 58 ((148479+15*S.U.natDegree)/58) 4 1
   rfl rfl ⟨0,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have pay:=bound _ (f.witness jS)
 unfold y z m
 omega
theorem jointr81x2048x159(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+2047\/4*z+2049<=y\/20480<=y\/47*m<=149503+7*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 5 J e jn en gd ed num GA Cz Kl 16384
  (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
 by_cases out:S.U.natDegree≠128*S.e.natDegree+2048\/20480<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
 have hn:linear emb Kl≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 159 (by omega)
 have u:abG S 1 0 159 0 16384:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have v:=(f.ae1 rfl (T:=2048) (c:=318) (by omega) (by omega)).2
 have jS:=umB.ad1 u v 9 7 2047 47 ((149503+7*S.U.natDegree)/47) 3 1
   rfl rfl ⟨0,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have pay:=bound _ (f.witness jS)
 unfold y z m
 omega
theorem jointu81a(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  4*z+2048<=y\/16384<=y\/98*m<=90000+15*y\/49*m<=74751+3*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases out:512*S.e.natDegree+2048<=S.U.natDegree\/16384<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb Os).natDegree=4096:=Kt emb Os 12 aUk.1 aUk.2
 have hn:linear emb Os≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 31 (by omega)
 have u:abG S 1 0 31 0 4096:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have G4:S.U.natDegree=512*S.e.natDegree+256\/S.U.natDegree=512*S.e.natDegree+512\/S.U.natDegree=512*S.e.natDegree+1024\/S.U.natDegree=512*S.e.natDegree+1536:=by omega
 rcases G4 with hv|hv|hv|hv
 ·have v:=(f.ae1 rfl (T:=256) (c:=62) hv (by omega)).2
  have jS:=umB.ad1 u v 20 15 255 98 ((82175+15*S.U.natDegree)/98) 4 1
    rfl rfl ⟨0,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  have pay:=bound _ (f.witness jS)
  unfold m y
  omega
 ·have v:=(f.ae1 rfl (T:=512) (c:=62) hv (by omega)).2
  have jS:=umB.ad1 u v 19 7 511 74 ((78335+7*S.U.natDegree)/74) 3 1
    rfl rfl ⟨0,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  have pay:=bound _ (f.witness jS)
  unfold m y
  omega
 ·have v:=(f.ae1 rfl (T:=1024) (c:=62) hv (by omega)).2
  have jS:=umB.ad1 u v 18 3 1023 49 ((74751+3*S.U.natDegree)/49) 2 1
    rfl rfl ⟨0,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  have pay:=bound _ (f.witness jS)
  unfold m y
  omega
 ·have v:=(f.ae1 rfl (T:=1536) (c:=62) hv (by omega)).2
  have jS:=umB.ad1 u v 19 7 511 74 ((78335+7*S.U.natDegree)/74) 3 3
    rfl rfl ⟨1,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  have pay:=bound _ (f.witness jS)
  unfold m y
  omega
theorem jointu81b(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  4*z+2048<=y\/13312<=y\/112*m<=78079+15*y\/58*m<=87039+3*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases out:512*S.e.natDegree+2048<=S.U.natDegree\/13312<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb Os).natDegree=4096:=Kt emb Os 12 aUk.1 aUk.2
 have hn:linear emb Os≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 25 (by omega)
 have u:abG S 1 0 25 0 4096:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have G4:S.U.natDegree=512*S.e.natDegree+256\/S.U.natDegree=512*S.e.natDegree+512\/S.U.natDegree=512*S.e.natDegree+1024\/S.U.natDegree=512*S.e.natDegree+1536:=by omega
 rcases G4 with hv|hv|hv|hv
 ·have v:=(f.ae1 rfl (T:=256) (c:=50) hv (by omega)).2
  have jS:=umB.ad1 u v 19 15 255 112 ((78079+15*S.U.natDegree)/112) 4 1
    rfl rfl ⟨0,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  have pay:=bound _ (f.witness jS)
  unfold m y
  omega
 ·have v:=(f.ae1 rfl (T:=512) (c:=50) hv (by omega)).2
  have jS:=umB.ad1 u v 16 7 511 76 ((66047+7*S.U.natDegree)/76) 3 1
    rfl rfl ⟨0,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  have pay:=bound _ (f.witness jS)
  unfold m y
  omega
 ·have v:=(f.ae1 rfl (T:=1024) (c:=50) hv (by omega)).2
  have jS:=umB.ad1 u v 21 3 1023 58 ((87039+3*S.U.natDegree)/58) 2 1
    rfl rfl ⟨0,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  have pay:=bound _ (f.witness jS)
  unfold m y
  omega
 ·have v:=(f.ae1 rfl (T:=1536) (c:=50) hv (by omega)).2
  have jS:=umB.ad1 u v 16 7 511 76 ((66047+7*S.U.natDegree)/76) 3 3
    rfl rfl ⟨1,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  have pay:=bound _ (f.witness jS)
  unfold m y
  omega
theorem jointr81mid64(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^6))(ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+4095\/4*z+4097<=y\/y<=4096\/6145<=y\/50*m<=23*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 6 J e jn en gd ed num GA Ih FY 8192
  (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
 by_cases out:S.U.natDegree≠256*S.e.natDegree+4096\/S.U.natDegree<=4096\/6145<=S.U.natDegree
 ·unfold y z;omega
 have pay:=bound _ (f.witness (umB.proof81.peak64 emb f (by omega) (by omega) (by omega)))
 unfold y z m
 omega
section
variable {F:Type} [Field F] [CharP F 2]{S:Source F}
private theorem swap83{a b c d A B C D T U:ℕ}(u:abG S a b c d T)(v:abG S A B C D U)
 (m n k r M j q:ℕ)(t:T=j*(k+1))(t':U=q*(k+1))(odd:Nat.Coprime j q)(jp:0<j)(small:n<j)
 (rp:0<r)(rl:r<=S.ℓ)(high:m*(d+T)+n*(D+U)+k<(M+1)*r)
 (count:(m*c+n*C+k+1)*r<(m+1)*(n+1)*(k+1)):Pb S M:=by
 apply FU u v (flat S) m n 0 k r M rp rl _ (by simpa using high) (by simpa using count)
 rintro⟨i,l,w,x⟩ ⟨i',l',w',x'⟩ eq
 simp only[t,t',mul_zero,add_zero,<-mul_assoc,<-add_mul] at eq
 have ex:=congrArg (fun b:ℕ=>b%(k+1)) eq
 rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at ex
 rw[ex] at eq
 replace eq:=Nat.eq_of_mul_eq_mul_right (show 0<k+1 by omega) (Nat.add_right_cancel eq)
 have code:l.val*q ≡ l'.val*q [MOD j]:=by
  have e:=congrArg (fun b:ℕ=>b%(j)) eq
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right] at e
  exact e
 have ll:=Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime
   odd code) (by omega) (by omega)
 rw[ll] at eq
 have ii:=Nat.eq_of_mul_eq_mul_right (by positivity:0<j) (Nat.add_right_cancel eq)
 ext<;>dsimp only<;>omega
end
theorem jointr83s192(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+24448\/4*z+24704<=y\/32768<=y\/127*m<=40959+44*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 5 J e jn en gd ed num GA Cz Kl 16384
  (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
 by_cases out:S.U.natDegree≠128*S.e.natDegree+24576\/32768<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
 have hn:linear emb Kl≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 255 (by omega)
 have u:abG S 1 0 255 0 16384:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have v:=(f.ae1 rfl (T:=24576) (c:=510) (by omega) (by omega)).2
 have jS:=swap83 v u 44 2 8191 127 ((40959+44*S.U.natDegree)/127) 3 2
  rfl rfl (by decide) (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have pay:=bound _ (f.witness jS)
 unfold y z m
 omega
theorem jointr83s9(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+4096\/4*z+5120<=y\/12800<=y\/510*m<=33279+77*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases out:S.U.natDegree≠512*S.e.natDegree+4608\/12800<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb Os).natDegree=4096:=Kt emb Os 12 aUk.1 aUk.2
 have hn:linear emb Os≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 24 (by omega)
 have u:abG S 1 0 24 0 4096:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have v:=(f.ae1 rfl (T:=4608) (c:=48) (by omega) (by omega)).2
 have jS:=swap83 v u 77 8 511 510 ((33279+77*S.U.natDegree)/510) 9 8
  rfl rfl (by decide) (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have pay:=bound _ (f.witness jS)
 unfold y z m
 omega
theorem jointr83s10(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+4608\/4*z+5632<=y\/12800<=y\/489*m<=17407+106*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases out:S.U.natDegree≠512*S.e.natDegree+5120\/12800<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb Os).natDegree=4096:=Kt emb Os 12 aUk.1 aUk.2
 have hn:linear emb Os≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 24 (by omega)
 have u:abG S 1 0 24 0 4096:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have v:=(f.ae1 rfl (T:=5120) (c:=48) (by omega) (by omega)).2
 have jS:=swap83 v u 106 4 1023 489 ((17407+106*S.U.natDegree)/489) 5 4
  rfl rfl (by decide) (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have pay:=bound _ (f.witness jS)
 unfold y z m
 omega
theorem jointr83s11(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+5120\/4*z+6144<=y\/12800<=y\/509*m<=41471+67*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases out:S.U.natDegree≠512*S.e.natDegree+5632\/12800<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb Os).natDegree=4096:=Kt emb Os 12 aUk.1 aUk.2
 have hn:linear emb Os≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 24 (by omega)
 have u:abG S 1 0 24 0 4096:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have v:=(f.ae1 rfl (T:=5632) (c:=48) (by omega) (by omega)).2
 have jS:=swap83 v u 67 10 511 509 ((41471+67*S.U.natDegree)/509) 11 8
  rfl rfl (by decide) (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have pay:=bound _ (f.witness jS)
 unfold y z m
 omega
theorem jointr83s13(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+6144\/4*z+7168<=y\/12800<=y\/507*m<=49663+60*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases out:S.U.natDegree≠512*S.e.natDegree+6656\/12800<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb Os).natDegree=4096:=Kt emb Os 12 aUk.1 aUk.2
 have hn:linear emb Os≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 24 (by omega)
 have u:abG S 1 0 24 0 4096:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have v:=(f.ae1 rfl (T:=6656) (c:=48) (by omega) (by omega)).2
 have jS:=swap83 v u 60 12 511 507 ((49663+60*S.U.natDegree)/507) 13 8
  rfl rfl (by decide) (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have pay:=bound _ (f.witness jS)
 unfold y z m
 omega
theorem jointr83s14(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+6656\/4*z+7680<=y\/12800<=y\/497*m<=25599+80*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases out:S.U.natDegree≠512*S.e.natDegree+7168\/12800<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb Os).natDegree=4096:=Kt emb Os 12 aUk.1 aUk.2
 have hn:linear emb Os≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 24 (by omega)
 have u:abG S 1 0 24 0 4096:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have v:=(f.ae1 rfl (T:=7168) (c:=48) (by omega) (by omega)).2
 have jS:=swap83 v u 80 6 1023 497 ((25599+80*S.U.natDegree)/497) 7 4
  rfl rfl (by decide) (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have pay:=bound _ (f.witness jS)
 unfold y z m
 omega
theorem jointr83s15(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+7168\/4*z+8192<=y\/12800<=y\/507*m<=57855+55*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases out:S.U.natDegree≠512*S.e.natDegree+7680\/12800<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb Os).natDegree=4096:=Kt emb Os 12 aUk.1 aUk.2
 have hn:linear emb Os≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 24 (by omega)
 have u:abG S 1 0 24 0 4096:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have v:=(f.ae1 rfl (T:=7680) (c:=48) (by omega) (by omega)).2
 have jS:=swap83 v u 55 14 511 507 ((57855+55*S.U.natDegree)/507) 15 8
  rfl rfl (by decide) (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have pay:=bound _ (f.witness jS)
 unfold y z m
 omega
theorem jointv83k5(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=2304\/3072<=y\/(z<=0/\y<=2560/\m<=560)\/(128<=z/\511*m<=28735+98*y):=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases out:S.U.natDegree<=2304\/3072<=S.U.natDegree
 ·unfold y;omega
 by_cases ep:0<S.e.natDegree
 ·have pay:=bound _ (f.witness (ut4.a2z emb f ep ((28735+98*S.U.natDegree)/511) 5 98 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
  unfold y z m
  omega
 have pay:=bound _ (f.witness (f.hNG (by omega) (by omega)))
 unfold y z m
 omega
theorem ihY(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+960\/4*z+1088<=y\/19520<=y\/68*m<=148479+15*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 5 J e jn en gd ed num GA Cz Kl 16384
  (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
 by_cases out:S.U.natDegree≠128*S.e.natDegree+1024\/19520<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
 have hn:linear emb Kl≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 152 (by omega)
 have u:abG S 1 0 152 0 16384:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have v:=(f.ae1 rfl (T:=1024) (c:=304) (by omega) (by omega)).2
 have jS:=umB.ad1 u v 9 15 1023 68 ((148479+15*S.U.natDegree)/68) 4 1
   rfl rfl ⟨0,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have pay:=bound _ (f.witness jS)
 unfold y z m
 omega
section
variable {F:Type} [Field F] [CharP F 2]
theorem elz{S:Source F}{d D:ℕ}(u:abG S 0 256 0 d D)
 (v:abG S 1 0 72 0 8192)(pad:ahm S 1 0 39 0)
 (m n k b r M:ℕ)(kp:0<k)(cap:k+b<=D)(budget:b<=n*33)
 (gap:∀t:Fin (n+1),0<t.val->k+b<=t.val*8192%D/\t.val*8192%D+k<=D)
 (pos:0<r)(rl:r<=S.ℓ)(high:m*(d+D)+n*8192+(k+b-1)<(M+1)*r)
 (count:(n*72+k)*r<(∑ l:Fin (n+1),(m+1)*(if l.val=0 then k+b else k))):Pb S M:=by
 let W (l:Fin (n+1)):=if l.val=0 then k+b else k
 let I:=Σ l:Fin (n+1),Fin (m+1)×Fin (W l)
 let T (z:I):=m*d+(z.2.1.val*D+z.1.val*8192+z.2.2.val)
 have Q3 (z:I):ahm S n (m*256) (n*72+k-1) (T z):=by
  obtain⟨l,i,x⟩:=z
  have hx:=x.isLt
  unfold W at hx
  have h:=((((u.mix m i).mul (v.2.pow l.val)).mul (pad.pow (n-l.val))).shift x.val)
  simp only[mul_zero,mul_one,zero_add,add_zero] at h
  dsimp only[T]
  convert h.raise (c':=n*72+k-1) (by split at hx<;>omega) using 1<;>omega
 have h7 (l:Fin (n+1))(x:Fin (W l)):x.val<k+b:=by
  have h:=x.isLt
  unfold W at h
  split at h<;>omega
 have sep (l l':Fin (n+1))(i i':ℕ)(x:Fin (W l))(x':Fin (W l'))(lt:l.val<l'.val)
   (eq:i*D+l.val*8192+x.val=i'*D+l'.val*8192+x'.val):False:=by
  have hx:=h7 l x
  have hx':x'.val<k:=by
   have e:W l'=k:=by unfold W;exact if_neg (by omega)
   exact lt_of_lt_of_eq x'.isLt e
  let t:Fin (n+1):=⟨l'.val-l.val,by omega⟩
  obtain⟨lo,hi⟩:=gap t (by dsimp [t];omega)
  have eq':i*D+x.val=i'*D+(t.val*8192+x'.val):=by dsimp [t];omega
  have mo:=congrArg (fun a:ℕ=>a%D) eq'
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (hx.trans_le cap),Nat.add_mod,
    Nat.mod_eq_of_lt (by omega:x'.val<D),
    Nat.mod_eq_of_lt (by omega:t.val*8192%D+x'.val<D)] at mo
  omega
 apply b0t T Q3 r M pos rl
 ·rintro⟨l,i,x⟩ ⟨l',i',x'⟩ eq
  dsimp only[T] at eq
  replace eq:=Nat.add_left_cancel eq
  have hl:l=l':=by
   apply Fin.ext
   rcases lt_trichotomy l.val l'.val with lt|et|gt
   ·exact(sep l l' _ _ x x' lt eq).elim
   ·exact et
   ·exact(sep l' l _ _ x' x gt eq.symm).elim
  subst l'
  have hx:=(h7 l x).trans_le cap
  have hx':=(h7 l x').trans_le cap
  have eq':i.val*D+x.val=i'.val*D+x'.val:=by omega
  have ex:=congrArg (fun a:ℕ=>a%D) eq'
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hx'] at ex
  rw[ex] at eq'
  have ii:=Nat.eq_of_mul_eq_mul_right (show 0<D by omega) (Nat.add_right_cancel eq')
  rw[Fin.ext ii,Fin.ext ex]
 ·rintro⟨l,i,x⟩
  dsimp only[T]
  have hx:=h7 l x
  have h:=Nat.mul_le_mul_right D (show i.val<=m by omega)
  rw[Nat.mul_add] at high
  omega
 ·rw [Nat.sub_add_cancel (by omega:1<=n*72+k)]
  simp only[I,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact count
end
section
variable {F:Type} [Field F] [CharP F 2]
theorem step817c76{S:Source F}{d D:ℕ}(u:abG S 0 256 0 d D)
 (v:abG S 1 0 76 0 8192)(pad:ahm S 1 0 43 0)
 (m n k b r M:ℕ)(kp:0<k)(cap:k+b<=D)(budget:b<=n*33)
 (gap:∀t:Fin (n+1),0<t.val->k+b<=t.val*8192%D/\t.val*8192%D+k<=D)
 (pos:0<r)(rl:r<=S.ℓ)(high:m*(d+D)+n*8192+(k+b-1)<(M+1)*r)
 (count:(n*76+k)*r<(∑ l:Fin (n+1),(m+1)*(if l.val=0 then k+b else k))):Pb S M:=by
 let W (l:Fin (n+1)):=if l.val=0 then k+b else k
 let I:=Σ l:Fin (n+1),Fin (m+1)×Fin (W l)
 let T (z:I):=m*d+(z.2.1.val*D+z.1.val*8192+z.2.2.val)
 have Q3 (z:I):ahm S n (m*256) (n*76+k-1) (T z):=by
  obtain⟨l,i,x⟩:=z
  have hx:=x.isLt
  unfold W at hx
  have h:=((((u.mix m i).mul (v.2.pow l.val)).mul (pad.pow (n-l.val))).shift x.val)
  simp only[mul_zero,mul_one,zero_add,add_zero] at h
  dsimp only[T]
  convert h.raise (c':=n*76+k-1) (by split at hx<;>omega) using 1<;>omega
 have h7 (l:Fin (n+1))(x:Fin (W l)):x.val<k+b:=by
  have h:=x.isLt
  unfold W at h
  split at h<;>omega
 have sep (l l':Fin (n+1))(i i':ℕ)(x:Fin (W l))(x':Fin (W l'))(lt:l.val<l'.val)
   (eq:i*D+l.val*8192+x.val=i'*D+l'.val*8192+x'.val):False:=by
  have hx:=h7 l x
  have hx':x'.val<k:=by
   have e:W l'=k:=by unfold W;exact if_neg (by omega)
   exact lt_of_lt_of_eq x'.isLt e
  let t:Fin (n+1):=⟨l'.val-l.val,by omega⟩
  obtain⟨lo,hi⟩:=gap t (by dsimp [t];omega)
  have eq':i*D+x.val=i'*D+(t.val*8192+x'.val):=by dsimp [t];omega
  have mo:=congrArg (fun a:ℕ=>a%D) eq'
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (hx.trans_le cap),Nat.add_mod,
    Nat.mod_eq_of_lt (by omega:x'.val<D),
    Nat.mod_eq_of_lt (by omega:t.val*8192%D+x'.val<D)] at mo
  omega
 apply b0t T Q3 r M pos rl
 ·rintro⟨l,i,x⟩ ⟨l',i',x'⟩ eq
  dsimp only[T] at eq
  replace eq:=Nat.add_left_cancel eq
  have hl:l=l':=by
   apply Fin.ext
   rcases lt_trichotomy l.val l'.val with lt|et|gt
   ·exact(sep l l' _ _ x x' lt eq).elim
   ·exact et
   ·exact(sep l' l _ _ x' x gt eq.symm).elim
  subst l'
  have hx:=(h7 l x).trans_le cap
  have hx':=(h7 l x').trans_le cap
  have eq':i.val*D+x.val=i'.val*D+x'.val:=by omega
  have ex:=congrArg (fun a:ℕ=>a%D) eq'
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hx'] at ex
  rw[ex] at eq'
  have ii:=Nat.eq_of_mul_eq_mul_right (show 0<D by omega) (Nat.add_right_cancel eq')
  rw[Fin.ext ii,Fin.ext ex]
 ·rintro⟨l,i,x⟩
  dsimp only[T]
  have hx:=h7 l x
  have h:=Nat.mul_le_mul_right D (show i.val<=m by omega)
  rw[Nat.mul_add] at high
  omega
 ·rw [Nat.sub_add_cancel (by omega:1<=n*76+k)]
  simp only[I,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact count
end
section
variable {F:Type} [Field F] [CharP F 2]
theorem step817c63{S:Source F}{d D:ℕ}(u:abG S 0 256 0 d D)
 (v:abG S 1 0 63 0 8192)(pad:ahm S 1 0 15 0)
 (m n k b r M:ℕ)(kp:0<k)(cap:k+b<=D)(budget:b<=n*48)
 (gap:∀t:Fin (n+1),0<t.val->k+b<=t.val*8192%D/\t.val*8192%D+k<=D)
 (pos:0<r)(rl:r<=S.ℓ)(high:m*(d+D)+n*8192+(k+b-1)<(M+1)*r)
 (count:(n*63+k)*r<(∑ l:Fin (n+1),(m+1)*(if l.val=0 then k+b else k))):Pb S M:=by
 let W (l:Fin (n+1)):=if l.val=0 then k+b else k
 let I:=Σ l:Fin (n+1),Fin (m+1)×Fin (W l)
 let T (z:I):=m*d+(z.2.1.val*D+z.1.val*8192+z.2.2.val)
 have Q3 (z:I):ahm S n (m*256) (n*63+k-1) (T z):=by
  obtain⟨l,i,x⟩:=z
  have hx:=x.isLt
  unfold W at hx
  have h:=((((u.mix m i).mul (v.2.pow l.val)).mul (pad.pow (n-l.val))).shift x.val)
  simp only[mul_zero,mul_one,zero_add,add_zero] at h
  dsimp only[T]
  convert h.raise (c':=n*63+k-1) (by split at hx<;>omega) using 1<;>omega
 have h7 (l:Fin (n+1))(x:Fin (W l)):x.val<k+b:=by
  have h:=x.isLt
  unfold W at h
  split at h<;>omega
 have sep (l l':Fin (n+1))(i i':ℕ)(x:Fin (W l))(x':Fin (W l'))(lt:l.val<l'.val)
   (eq:i*D+l.val*8192+x.val=i'*D+l'.val*8192+x'.val):False:=by
  have hx:=h7 l x
  have hx':x'.val<k:=by
   have e:W l'=k:=by unfold W;exact if_neg (by omega)
   exact lt_of_lt_of_eq x'.isLt e
  let t:Fin (n+1):=⟨l'.val-l.val,by omega⟩
  obtain⟨lo,hi⟩:=gap t (by dsimp [t];omega)
  have eq':i*D+x.val=i'*D+(t.val*8192+x'.val):=by dsimp [t];omega
  have mo:=congrArg (fun a:ℕ=>a%D) eq'
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (hx.trans_le cap),Nat.add_mod,
    Nat.mod_eq_of_lt (by omega:x'.val<D),
    Nat.mod_eq_of_lt (by omega:t.val*8192%D+x'.val<D)] at mo
  omega
 apply b0t T Q3 r M pos rl
 ·rintro⟨l,i,x⟩ ⟨l',i',x'⟩ eq
  dsimp only[T] at eq
  replace eq:=Nat.add_left_cancel eq
  have hl:l=l':=by
   apply Fin.ext
   rcases lt_trichotomy l.val l'.val with lt|et|gt
   ·exact(sep l l' _ _ x x' lt eq).elim
   ·exact et
   ·exact(sep l' l _ _ x' x gt eq.symm).elim
  subst l'
  have hx:=(h7 l x).trans_le cap
  have hx':=(h7 l x').trans_le cap
  have eq':i.val*D+x.val=i'.val*D+x'.val:=by omega
  have ex:=congrArg (fun a:ℕ=>a%D) eq'
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hx'] at ex
  rw[ex] at eq'
  have ii:=Nat.eq_of_mul_eq_mul_right (show 0<D by omega) (Nat.add_right_cancel eq')
  rw[Fin.ext ii,Fin.ext ex]
 ·rintro⟨l,i,x⟩
  dsimp only[T]
  have hx:=h7 l x
  have h:=Nat.mul_le_mul_right D (show i.val<=m by omega)
  rw[Nat.mul_add] at high
  omega
 ·rw [Nat.sub_add_cancel (by omega:1<=n*63+k)]
  simp only[I,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact count
end
theorem full817wide64High(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^6))(ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=18432\/19712<=y\/y<=4*z+8192\/4*z+16128<=y\/3*m+352<=y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 6 J e jn en gd ed num GA Ih FY 8192
  (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
 by_cases out:S.U.natDegree<=256*S.e.natDegree+8192\/256*S.e.natDegree+16128<=S.U.natDegree\/S.U.natDegree<=18432\/19712<=S.U.natDegree
 ·unfold y z;omega
 obtain⟨g,pd⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=a.natDegree by omega)
 have hd:(linear emb FY).natDegree=8192:=Kt emb FY 13 unA.1 unA.2
 by_cases e:g=48
 ·subst g
  obtain⟨u,v⟩:=umB.aDU f hd 48 76 pd (by decide) (by omega)
  have jS:=umB.ad1 u v 11 1 4095 19 ((94207+S.U.natDegree)/19) 1 3
   rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  have pay:=bound _ (f.witness jS)
  unfold y z m
  omega
 have pad:ahm S 1 0 43 0:=by
  refine⟨1,one_ne_zero,natDegree_one,OX S.e,(aev S.e).trans (by omega),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 obtain⟨v,u⟩:=umB.aDU f hd g 76 pd (by omega) (by omega)
 have win (jS:Pb S ((S.U.natDegree-352)/3)):3*m+352<=y:=by
  have pay:=bound _ (f.witness jS)
  unfold y m
  omega
 right;right;right;right
 apply win
 by_cases e33:g=33
 ·subst g
  exact step817c76 u v pad 72 16 256 528 242 _ (by decide) (by decide) (by decide)
   (by decide+kernel) (by decide) (by rw[f.len];decide) (by omega) (by decide+kernel)
 by_cases e43:g=43
 ·subst g
  exact step817c76 u v pad 30 3 1024 0 101 _ (by decide) (by decide) (by decide)
   (by decide+kernel) (by decide) (by rw[f.len];decide) (by omega) (by decide+kernel)
 have K3:∀q:Fin 63,34<=q.val->q.val≠43->q.val≠48->
   ∀t:Fin (4+1),0<t.val->512+0<=t.val*8192%(256*q.val)/\t.val*8192%(256*q.val)+512<=256*q.val:=by decide+kernel
 exact step817c76 u v pad 48 4 512 0 153 _ (by decide) (by omega) (by decide)
   (K3 ⟨g,by omega⟩ (by dsimp;omega) e43 e)
   (by decide) (by rw[f.len];decide) (by omega) (by decide+kernel)
theorem full817gap48(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^6))(ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+12287\/4*z+12289<=y\/y<=12799\/16384<=y\/3*m<=y+500:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 6 J e jn en gd ed num GA Ih FY 8192
  (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
 by_cases out:S.U.natDegree<=256*S.e.natDegree+12287\/256*S.e.natDegree+12289<=S.U.natDegree\/S.U.natDegree<=12799\/16384<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb FY).natDegree=8192:=Kt emb FY 13 unA.1 unA.2
 have pad:ahm S 1 0 15 0:=by
  refine⟨1,one_ne_zero,natDegree_one,OX S.e,(aev S.e).trans (by omega),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 obtain⟨v,u⟩:=umB.aDU f hd 48 63 (by omega) (by decide) (by omega)
 have jS:=step817c63 u v pad 86 2 3964 96 255 ((S.U.natDegree+500)/3) (by decide) (by decide) (by decide)
  (by decide+kernel) (by decide) (by rw[f.len];decide) (by omega) (by decide+kernel)
 have pay:=bound _ (f.witness jS)
 unfold y z m
 omega
open umB in
theorem full817lowg(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^6))(ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+127\/4*z+129<=y\/1920*m<=1572864+448*y+45*z:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 6 J e jn en gd ed num GA Ih FY 8192
  (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
 have hd:(linear emb FY).natDegree=8192:=Kt emb FY 13 unA.1 unA.2
 by_cases out:S.U.natDegree<=256*S.e.natDegree+127\/256*S.e.natDegree+129<=S.U.natDegree
 ·unfold y z;omega
 have jS:Pb S ((24576+7*S.U.natDegree+45*S.e.natDegree)/30):=
  iIb f hd (by omega) (iOy emb) (45*S.e.natDegree) 30 (by omega) (by decide) (by decide) (by omega) (by omega)
 have pay:=bound _ (f.witness jS)
 unfold y z m
 omega
theorem ih0(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^6))(ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+8192\/4*z+16128<=y\/y<=10752\/18688<=y\/3*m<=y\/(y<=4*z+12288/\4*z+12288<=y/\y<=15872/\19*m<=86015+y):=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 6 J e jn en gd ed num GA Ih FY 8192
  (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
 by_cases out:S.U.natDegree<=256*S.e.natDegree+8192\/256*S.e.natDegree+16128<=S.U.natDegree\/S.U.natDegree<=10752\/18688<=S.U.natDegree
 ·unfold y z;omega
 obtain⟨g,pd⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=a.natDegree by omega)
 have hd:(linear emb FY).natDegree=8192:=Kt emb FY 13 unA.1 unA.2
 by_cases e:g=48
 ·subst g
  by_cases sm:a.natDegree<=64
  ·obtain⟨u,v⟩:=umB.aDU f hd 48 64 pd (by decide) sm
   have jS:=umB.ad1 u v 10 1 4095 19 ((86015+S.U.natDegree)/19) 1 3
    rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
   have pay:=bound _ (f.witness jS)
   unfold y z m
   omega
  obtain⟨u,v⟩:=umB.aDU f hd 48 72 pd (by decide) (by omega)
  have jS:=umB.ad1 u v 11 1 4095 20 ((94207+S.U.natDegree)/20) 1 3
   rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  have pay:=bound _ (f.witness jS)
  unfold y z m
  omega
 have pad:ahm S 1 0 39 0:=by
  refine⟨1,one_ne_zero,natDegree_one,OX S.e,(aev S.e).trans (by omega),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 obtain⟨v,u⟩:=umB.aDU f hd g 72 pd (by omega) (by omega)
 have win (jS:Pb S (S.U.natDegree/3)):3*m<=y:=by
  have pay:=bound _ (f.witness jS)
  unfold y m
  omega
 right;right;right;right;left
 apply win
 by_cases e33:g=33
 ·subst g
  exact elz u v pad 72 16 256 528 253 _ (by decide) (by decide) (by decide)
   (by decide+kernel) (by decide) (by rw[f.len];decide) (by omega) (by decide+kernel)
 by_cases e43:g=43
 ·subst g
  exact elz u v pad 30 3 1024 0 102 _ (by decide) (by decide) (by decide)
   (by decide+kernel) (by decide) (by rw[f.len];decide) (by omega) (by decide+kernel)
 have K3:∀q:Fin 63,34<=q.val->q.val≠43->q.val≠48->
   ∀t:Fin (4+1),0<t.val->512+0<=t.val*8192%(256*q.val)/\t.val*8192%(256*q.val)+512<=256*q.val:=by decide+kernel
 exact elz u v pad 48 4 512 0 156 _ (by decide) (by omega) (by decide)
   (K3 ⟨g,by omega⟩ (by dsimp;omega) e43 e)
   (by decide) (by rw[f.len];decide) (by omega) (by decide+kernel)
theorem ibO(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  4*z+2048<=y\/8448<=y\/59*m<=74751+3*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases out:512*S.e.natDegree+2048<=S.U.natDegree\/8448<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb Os).natDegree=4096:=Kt emb Os 12 aUk.1 aUk.2
 have hn:linear emb Os≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 16 (by omega)
 have u:abG S 1 0 16 0 4096:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have G4:S.U.natDegree=512*S.e.natDegree+256\/S.U.natDegree=512*S.e.natDegree+512\/S.U.natDegree=512*S.e.natDegree+1024\/S.U.natDegree=512*S.e.natDegree+1536:=by omega
 rcases G4 with hv|hv|hv|hv
 ·have v:=(f.ae1 rfl (T:=256) (c:=32) hv (by omega)).2
  have jS:=umB.ad1 u v 21 15 255 152 ((74751+3*S.U.natDegree)/59) 4 1
    rfl rfl ⟨0,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  have pay:=bound _ (f.witness jS)
  unfold m y
  omega
 ·have v:=(f.ae1 rfl (T:=512) (c:=32) hv (by omega)).2
  have jS:=umB.ad1 u v 17 7 511 94 ((74751+3*S.U.natDegree)/59) 3 1
    rfl rfl ⟨0,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  have pay:=bound _ (f.witness jS)
  unfold m y
  omega
 ·have v:=(f.ae1 rfl (T:=1024) (c:=32) hv (by omega)).2
  have jS:=umB.ad1 u v 18 3 1023 59 ((74751+3*S.U.natDegree)/59) 2 1
    rfl rfl ⟨0,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  have pay:=bound _ (f.witness jS)
  unfold m y
  omega
 ·have v:=(f.ae1 rfl (T:=1536) (c:=32) hv (by omega)).2
  have jS:=umB.ad1 u v 17 7 511 94 ((74751+3*S.U.natDegree)/59) 3 3
    rfl rfl ⟨1,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
  have pay:=bound _ (f.witness jS)
  unfold m y
  omega
open umB in
theorem jointv87(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^6))(ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=12799\/13568<=y\/4*z+4096<=y\/100*m<=32*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 6 J e jn en gd ed num GA Ih FY 8192
  (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
 by_cases out:S.U.natDegree<=12799\/13568<=S.U.natDegree\/256*S.e.natDegree+4096<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb FY).natDegree=8192:=Kt emb FY 13 unA.1 unA.2
 suffices Pb S (32*S.U.natDegree/100) by
  have pay:=bound _ (f.witness this)
  unfold y m
  omega
 obtain le|k:=le_or_gt a.natDegree S.e.natDegree
 ·exact iIb f hd le (iOy emb) 2340 30 (by omega) (by decide) (by decide) (by omega) (by omega)
 obtain⟨s,pd⟩:=Nat.exists_eq_add_of_le k.le
 have d:s<16:=by omega
 obtain⟨u,v⟩:=aDU f hd s 52 pd (by omega) (by omega)
 by_cases g:¬2∣s
 ·exact ad1 u v 12 31 255 121 _ 5 s rfl (by omega) (by use s/2;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases r:¬4∣s
 ·exact ad1 u v 14 15 511 99 _ 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases j:¬8∣s
 ·exact ad1 u v 14 7 1023 70 _ 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 exact ad1 u v 10 3 2047 35 _ 2 1 rfl (by omega) (by decide) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
theorem ilB(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^6))(ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=4*z+4096\/8192<=y\/10*m<=4*y+1500\/(4*z+6144<=y/\44*m<=100351+3*y):=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 6 J e jn en gd ed num GA Ih FY 8192
  (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
 by_cases out:S.U.natDegree<=256*S.e.natDegree+4096\/8192<=S.U.natDegree
 ·unfold y z;omega
 obtain⟨g,pd⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=a.natDegree by omega)
 have lo:17<=g:=by omega
 have hi:g<=31:=by omega
 have hd:(linear emb FY).natDegree=8192:=Kt emb FY 13 unA.1 unA.2
 obtain⟨u,v⟩:=umB.aDU f hd g 31 pd (by omega) (by omega)
 right;right
 have G3 (ht:Pb S ((4*S.U.natDegree+1500)/10)):10*m<=4*y+1500:=by
  have pay:=bound _ (f.witness ht)
  unfold y m
  omega
 by_cases gg1:¬2∣g
 ·left
  exact G3 (umB.ad1 u v 13 31 255 174 _ 5 (g/1) rfl (by omega)
    (by use g/2;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
 by_cases gg2:¬4∣g
 ·left
  exact G3 (umB.ad1 u v 13 15 511 125 _ 4 (g/2) rfl (by omega)
    (by use g/4;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
 by_cases gg4:¬8∣g
 ·left
  exact G3 (umB.ad1 u v 11 7 1023 72 _ 3 (g/4) rfl (by omega)
    (by use g/8;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
 have he:g=24:=by omega
 subst g
 have jS:=umB.ad1 u v 12 3 2047 44 ((100351+3*S.U.natDegree)/44) 2 3
  rfl rfl ⟨1,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have pay:=bound _ (f.witness jS)
 right
 unfold y z m
 omega
theorem isJ(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  (z=0\/4608<y\/512*m<=28735+127*y) /\
  (y<=4096\/4608<y\/512*m<=28735+127*y) /\
  (y<=4096\/5120<y\/512*m<=28735+134*y) /\
  (y<=4096\/5632<y\/512*m<=28735+141*y) /\
  (y<=4096\/6144<y\/m<=2080) /\
  (z=0\/6400<y\/512*m<=28735+148*y):=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 refine⟨?_,?_,?_,?_,?_,?_⟩
 ·by_cases out:S.e.natDegree=0\/4608<S.U.natDegree
  ·omega
  have v:=bound _ (f.witness (uk4.fRt emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.U.natDegree<=4096\/4608<S.U.natDegree
  ·omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (uk4.fRt emb f ep (by omega)))
   omega
  have v:=bound _ (f.witness (unL.dyZ emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.U.natDegree<=4096\/5120<S.U.natDegree
  ·omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (uk4.iIJ emb f ep (by omega)))
   omega
  by_cases d9:a.natDegree=9
  ·have v:=bound _ (f.witness (unL.dyZ emb f (by omega) d9))
   omega
  have v:=bound _ (f.witness (unL.eru emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.U.natDegree<=4096\/5632<S.U.natDegree
  ·omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (uk4.iIK emb f ep (by omega)))
   omega
  by_cases d9:a.natDegree=9
  ·have v:=bound _ (f.witness (unL.dyZ emb f (by omega) d9))
   omega
  by_cases d10:a.natDegree=10
  ·have v:=bound _ (f.witness (unL.eru emb f (by omega) d10))
   omega
  have v:=bound _ (f.witness (unL.fRx emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.U.natDegree<=4096\/6144<S.U.natDegree
  ·omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (uk4.cMZ emb f ep (by omega)))
   omega
  by_cases d9:a.natDegree=9
  ·have v:=bound _ (f.witness (unL.dyZ emb f (by omega) d9))
   omega
  by_cases d10:a.natDegree=10
  ·have v:=bound _ (f.witness (unL.eru emb f (by omega) d10))
   omega
  by_cases d11:a.natDegree=11
  ·have v:=bound _ (f.witness (unL.fRx emb f (by omega) d11))
   omega
  have v:=bound _ (f.witness (unL.iIV emb f (by omega) (by omega)))
  omega
 ·by_cases out:S.e.natDegree=0\/6400<S.U.natDegree
  ·omega
  have v:=bound _ (f.witness (uk4.cMZ emb f (by omega) (by omega)))
  omega
theorem ilA(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^6))(ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=8192\/4*z+16384<=y\/128*m<=262144+33*y \/
  ((y=4*z+4096\/y=4*z+8192)/\1792*m<=6291456+277*y) \/
  (16128<y/\y=4*z+8192):=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 6 J e jn en gd ed num GA Ih FY 8192
  (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 obtain⟨M,wm,hb⟩:=f.iIQ
 have pay:=bound M wm
 omega
theorem ily(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L) :
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=16384\/32768<=y\/4*z+32768<=y \/
   (y<=21119/\1408*m<=10373120+183*y) \/
   (21120<=y/\100*m<=245000+37*y) \/
   (y=4*z+16384/\m<=y-15360) \/
   (y=4*z+1024/\896*m<=6291456+149*y):=by
 intro U y z m
 obtain⟨S,a,f,dy,sep,dz,bound⟩ := urb A B 5 J e jn en gd ed num GA Cz Kl 16384
  (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 obtain⟨M,w,hM⟩ := f.iIO
 have pay:=bound M w
 rcases hM with h | h | h | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
 ·left;unfold y;omega
 ·right;left;unfold y;omega
 ·right;right;left;unfold y z;omega
 ·right;right;right;left;unfold y m;exact⟨by omega,by omega⟩
 ·right;right;right;right;left;unfold y m;exact⟨by omega,by omega⟩
 ·right;right;right;right;right;left;unfold y z m;exact⟨by omega,by omega⟩
 ·right;right;right;right;right;right;unfold y z m;exact⟨by omega,by omega⟩
theorem izJ(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^6))(ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  (y<=3072\/9344<y\/65280*m<=2097152+32868*y) /\
  (y<=8192\/9856<y\/4*m<=8496+y) /\
  (y<=8192\/12288<=y\/4*m<=8656+y) /\
  (y<=12287\/14976<y\/4*m<=8656+y \/
    ((y=4*z+4096\/y=4*z+8192)/\7*m<=25731+y) \/
    (14080<y/\(y=4*z+2048\/y=4*z+4096)/\7*m<=25794+y) \/
    (14080<y/\y=4*z+8192)):=by
 intro U y z m
 obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num GA Ih FY 8192
  (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
 constructor
 ·by_cases lo:S.U.natDegree<=3072
  ·left;unfold y;lia
  by_cases hi:9344<S.U.natDegree
  ·right;left;unfold y;lia
  right;right
  have hd:(linear emb FY).natDegree=8192:=Kt emb FY 13 unA.1 unA.2
  have u0:=f.witness (unL.cMU emb f (by omega) (by omega))
  let B0:=(9258+132*S.U.natDegree)/256
  have u1:=f.ujm sep hd u0 36 1066 132 256 B0 (by omega)
   (by omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  let c:=S.U.natDegree/256
  let B1:=(8192+100*c+128*S.U.natDegree)/255
  have u2:=f.ujm sep hd u1 c (100*c) 128 255 B1 (by unfold c;omega)
   (by unfold B0 c;omega) (by unfold B1 c;omega) (by decide) (by decide)
   (by unfold B1 c;omega) (by unfold c;omega)
  have v:=bound _ u2
  unfold B1 c at v
  unfold y m;lia
 obtain⟨M,w,a1,a2,a3⟩:=Frame.jdB f
 have val:=bound _ w
 refine⟨?_,?_,?_⟩
 ·clear a2 a3;unfold y m;lia
 ·clear a1 a3;unfold y m;lia
 ·clear a1 a2;unfold y z m;lia
theorem izI(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  (y<=8832\/15744<y\/128*m<=18946+67*y) /\
  (y<9536\/32768<=y\/7552*m<=2097152+3771*y) /\
  (y<20608\/25408<y\/640*m<=4194304+138*y):=by
 intro U y m
 obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num GA Cz Kl 16384
  (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
 have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
 refine⟨?_,?_,?_⟩
 ·by_cases lo:S.U.natDegree<=8832
  ·left;unfold y;omega
  by_cases hi:15744<S.U.natDegree
  ·right;left;unfold y;omega
  right;right
  let M:=(16384+369+S.U.natDegree)/3
  have jS:=f.u1E hd 1 123 369 3 M (by omega) (.inl ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness jS
  let B0:=(16687+84*S.U.natDegree)/121
  have u1:=f.ujm sep hd u0 123 303 84 121 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  let B1:=(18946+67*S.U.natDegree)/128
  have u2:=f.ujm sep hd u1 123 2562 67 128 B1 (by omega)
   (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
   (by unfold B1;omega) (by decide)
  have v:=bound _ u2
  unfold B1 at v;unfold y m;omega
 ·by_cases lo:S.U.natDegree<9536
  ·left;unfold y;omega
  by_cases hi:32768<=S.U.natDegree
  ·right;left;unfold y;omega
  right;right
  let c:=S.U.natDegree/128
  have dc:max S.e.natDegree a.natDegree<=c:=by unfold c;omega
  let B1:=(16384+59*c+29*S.U.natDegree)/59
  have z8 {M0:ℕ}(w0:Witness S M0)(rm:M0+59*c<S.U.natDegree):7552*m<=2097152+3771*y:=by
   have u2:=f.ujm sep hd w0 c (59*c) 29 59 B1 dc rm (by unfold B1 c;omega) (by decide) (by decide)
    (by unfold B1 c;omega) (by omega)
   have v:=bound _ u2
   unfold B1 c at v;unfold y m;omega
  by_cases ub15744:S.U.natDegree<=15744
  ·let M:=(16384+369+S.U.natDegree)/3
   have jS:=f.u1E hd 1 123 369 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   let B0:=(16687+84*S.U.natDegree)/121
   have u1:=f.ujm sep hd (f.witness jS) 123 303 84 121 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B0b:=(18946+67*S.U.natDegree)/128
   have u1b:=f.ujm sep hd u1 123 2562 67 128 B0b (by omega)
    (by unfold B0;omega) (by unfold B0b;omega) (by decide) (by decide)
    (by unfold B0b;omega) (by decide)
   exact z8 u1b (by unfold B0b c;omega)
  by_cases ub18560:S.U.natDegree<=18560
  ·have u0:=f.witness (ukN.u8E emb f (by omega) (by omega))
   let B0:=(21316+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd u0 145 4932 65 128 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   exact z8 u1 (by unfold B0 c;omega)
  let M:=(16384+768+S.U.natDegree)/3
  have jS:=f.u1E hd 1 256 768 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  by_cases small73:S.U.natDegree<20992
  ·let B0:=(21632+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd (f.witness jS) 164 5248 65 128 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   exact z8 u1 (by unfold B0 c;omega)
  let B0:=(24576+65*S.U.natDegree)/128
  have u1:=f.ujm sep hd (f.witness jS) 256 8192 65 128 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  exact z8 u1 (by unfold B0 c;omega)
 ·by_cases lo:S.U.natDegree<20608
  ·left;unfold y;omega
  by_cases hi:25408<S.U.natDegree
  ·right;left;unfold y;omega
  right;right
  have u:=f.witness (ei6.gcb emb f (by omega) (by omega))
  have pay:=bound _ u
  unfold y m;omega
private def z5:uk4.aSI 6 4 aeK :=
 ⟨[iU 8542211722908621158,iU 10187867019154914841,iU 11861957741012952159,iU 14513158262217778723],
  [iU 13311555161612622764,iU 11907540216788691547,iU 4127530190234881313,iU 1947129985300564261],
  by decide,by decide,by decide+kernel,by decide+kernel⟩
private def H3:uk4.aSI 6 3 Os:=
 ⟨[iU 16521101737638755413,iU 2422357957737611825,iU 2990545450162614354],
  [iU 522772852359635064,iU 14325103950853898170,iU 11365852732186767204],by decide,by decide,by decide+kernel,by decide+kernel⟩
theorem iNg(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=6144\/7680<=y\/y<=4*z+4096\/4*z+5120<=y\/m<=1899:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases out:S.U.natDegree<=6144\/7680<=S.U.natDegree\/S.U.natDegree<=512*S.e.natDegree+4096\/512*S.e.natDegree+5120<=S.U.natDegree
 ·unfold y z;omega
 have hd:(linear emb Os).natDegree=4096:=Kt emb Os 12 aUk.1 aUk.2
 have hn:linear emb Os≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 obtain⟨a0,a1⟩:=f.u4e hd (by decide) 14 (by omega)
 have u:abG S 1 0 14 0 4096:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨_,hn,hd,a1⟩⟩
 have v:=(f.ae1 rfl (T:=4608) (c:=32) (by omega) (by omega)).2
 have jS:=umB.ad1 u v 15 7 511 76 1899 3 9 rfl rfl ⟨4,rfl⟩ (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide)
 have pay:=bound _ (f.witness jS)
 exact Or.inr (Or.inr (Or.inr (Or.inr pay)))
theorem ilC(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  ∀k:ℕ,0<k->((z<=0/\y<=↑(512*k))\/↑(512*(k+1))<=y\/511*m<=28735+↑(63+7*k)*y)/\((y<=↑(512*k)/\z<=↑(128*(k-1)))\/↑(512*(k+1))<=y\/(↑(128*k)<=z/\↑(512*k+256)<=y/\y<=↑(512*k+256))):=by
 intro U y z m k hk
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=128*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 refine⟨?_,by unfold z y;omega⟩
 by_cases out:S.e.natDegree=0\/512*(k+1)<=S.U.natDegree
 ·unfold y z
  omega
 have ep:0<S.e.natDegree:=by omega
 have hd:(linear emb Os).natDegree=4096:=Kt emb Os 12 aUk.1 aUk.2
 have v:=bound _ (f.witness (Frame.uv6 emb H3 f hd ep 7 63 k (63+7*k) 511 ((28735+(63+7*k)*S.U.natDegree)/511)
  (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by omega)))
 have w:511*m<=((28735+(63+7*k)*S.U.natDegree:ℕ):ℤ):=by unfold m;omega
 rw [dy] at w
 rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at w
 exact Or.inr (Or.inr w)
theorem ilD(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^8))(ed:B.den=e^(2^8))
  (num:2^8*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  ∀k:ℕ,0<k->((z<=0/\y<=↑(1024*k))\/↑(1024*(k+1))<=y\/1023*m<=30783+↑(63+15*k)*y)/\((y<=↑(1024*k)/\z<=↑(256*(k-1)))\/↑(1024*(k+1))<=y\/(↑(256*k)<=z/\↑(1024*k+512)<=y/\y<=↑(1024*k+512))):=by
 intro U y z m k hk
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 8 J e jn en gd ed num GA aeN aeK 2048
  (by decide) (Kt emb aeN 9 (by decide) (by decide+kernel)) cxY
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=256*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
 refine⟨?_,by unfold z y;omega⟩
 by_cases out:S.e.natDegree=0\/1024*(k+1)<=S.U.natDegree
 ·unfold y z
  omega
 have ep:0<S.e.natDegree:=by omega
 have hd:(linear emb aeK).natDegree=2048:=Kt emb aeK 11 b9Y.1 b9Y.2
 have v:=bound _ (f.witness (Frame.uv6 emb z5 f hd ep 15 63 k (63+15*k) 1023 ((30783+(63+15*k)*S.U.natDegree)/1023)
  (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by omega)))
 have w:1023*m<=((30783+(63+15*k)*S.U.natDegree:ℕ):ℤ):=by unfold m;omega
 rw [dy] at w
 rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at w
 exact Or.inr (Or.inr w)
private def H4:uk4.aSI 6 5 aoc:=
 ⟨[iU 3348391879536572598,iU 3678514060265569777,iU 15922918161983411569,iU 6456572746628595978,iU 6557172239744273133],
  [iU 9645992113161801127,iU 17795464645159555065,iU 11914166502144694313,iU 3464093762842752825,iU 11082509646057139594],by decide,by decide,by decide+kernel,by decide+kernel⟩
theorem ilE(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^9))(ed:B.den=e^(2^9))
  (num:2^9*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  ∀k:ℕ,0<k->(z<=0/\y<=↑(2048*k))\/↑(2048*(k+1))<=y\/2047*m<=31807+↑(63+31*k)*y:=by
 intro U y z m k hk
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 9 J e jn en gd ed num GA apf aoc 1024
  (by decide) (Kt emb apf 10 u4E.1 u4E.2) cxZ
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=512*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
 by_cases out:S.e.natDegree=0\/2048*(k+1)<=S.U.natDegree
 ·unfold y z
  omega
 have ep:0<S.e.natDegree:=by omega
 have hd:(linear emb aoc).natDegree=1024:=Kt emb aoc 10 ejc.1 ejc.2
 have v:=bound _ (f.witness (Frame.uv6 emb H4 f hd ep 31 63 k (63+31*k) 2047 ((31807+(63+31*k)*S.U.natDegree)/2047)
  (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by omega)))
 have w:2047*m<=((31807+(63+31*k)*S.U.natDegree:ℕ):ℤ):=by unfold m;omega
 rw [dy] at w
 rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at w
 exact Or.inr (Or.inr w)
theorem epp(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^6))(ed:B.den=e^(2^6))
  (num:2^6*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L) :
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  4*z+16384<=y \/
  1408*m<=2097152+395*y \/
  ((y=4*z+4096\/y=4*z+8192)/\12288<=y/\1792*m<=6291456+277*y) \/
  (16128 < y/\y=4*z+8192):=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩ := am9 A B 6 J e jn en gd ed num GA Ih FY 8192
  (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=64*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 obtain⟨M,wm,hb⟩ := f.iIR
 have pay:=bound M wm
 unfold y z m
 rcases hb with h | h | ⟨h1,h2,h3⟩ | ⟨h1,h2⟩
 ·left;omega
 ·right;left;omega
 ·right;right;left;exact⟨by rcases h1 with h1 | h1<;>[left;right]<;>omega,by omega,by omega⟩
 ·right;right;right;exact⟨by omega,by omega⟩
theorem epo(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L) :
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  4*z+4096<=y \/
  704*m<=2097152+203*y \/
  (y=4*z+1024/\(32768 < y\/896*m<=6291456+149*y)) \/
  y=4*z+2048 \/
  (z=0/\(y=512\/y=1024)):=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩ := am9 A B 5 J e jn en gd ed num GA Cz Kl 16384
  (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 obtain⟨M,wm,hb⟩ := f.fRv
 have pay:=bound M wm
 unfold y z m
 rcases hb with h | h | ⟨h1,h2⟩ | h | ⟨h1,h2⟩
 ·left;omega
 ·right;left;omega
 ·right;right;left;exact⟨by omega,by rcases h2 with h2 | h2<;>[left;right]<;>omega⟩
 ·right;right;right;left;omega
 ·right;right;right;right;exact⟨by omega,by rcases h2 with h2 | h2<;>[left;right]<;>omega⟩
theorem cti(A:CQ s p q R T)
    (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
    (J e:K[X])(jn:J≠0)(en:e≠0)
    (gd:A.tA B=J^(2^8))(ed:B.den=e^(2^8))
    (num:2^8*J.natDegree=524288+B.den.natDegree)
    (GA:Finset L) :
    let U:=Kr (C A.eta) B.num B.den
    let y:ℤ:=(U.natDegree:ℤ)
    let z:ℤ:=(B.den.natDegree:ℤ)
    let m:ℤ:=Sw (A.tA B) U GA
    (z=0\/1536 < y\/m<=148) /\
    (z=0\/2560 < y\/1023*m<=30783+93*y) /\
    (z=0\/3584 < y\/1023*m<=30783+108*y) /\
    (z=0\/4608 < y\/1023*m<=30783+123*y):=by
  intro U y z m
  obtain⟨S,a,f,dy,dz,bound⟩ := am9 A B 8 J e jn en gd ed num GA aeN aeK 2048
    (by decide) (Kt emb aeN 9 (by decide) (by decide+kernel)) cxY
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have top:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  have hd:(linear emb aeK).natDegree=2048:=Kt emb aeK 11 b9Y.1 b9Y.2
  refine⟨?_, ?_, ?_, ?_⟩
  · by_cases out:S.e.natDegree=0\/1536 < S.U.natDegree
    ·unfold y z;omega
    have ep:0 < S.e.natDegree:=by omega
    have v:=bound _ (f.witness (Frame.uv6 emb z5 f hd ep 15 63 1 79 1024 ((30783+79*S.U.natDegree)/1024)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
    unfold y z m;omega
  · by_cases out:S.e.natDegree=0\/2560 < S.U.natDegree
    ·unfold y z;omega
    have ep:0 < S.e.natDegree:=by omega
    have v:=bound _ (f.witness (Frame.uv6 emb z5 f hd ep 15 63 2 93 1023 ((30783+93*S.U.natDegree)/1023)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
    unfold y z m;omega
  · by_cases out:S.e.natDegree=0\/3584 < S.U.natDegree
    ·unfold y z;omega
    have ep:0 < S.e.natDegree:=by omega
    have v:=bound _ (f.witness (Frame.uv6 emb z5 f hd ep 15 63 3 108 1023 ((30783+108*S.U.natDegree)/1023)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
    unfold y z m;omega
  · by_cases out:S.e.natDegree=0\/4608 < S.U.natDegree
    ·unfold y z;omega
    have ep:0 < S.e.natDegree:=by omega
    have v:=bound _ (f.witness (Frame.uv6 emb z5 f hd ep 15 63 4 123 1023 ((30783+123*S.U.natDegree)/1023)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
    unfold y z m;omega
theorem iAm(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L) :
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=21119\/29184<=y\/4*z+32768<=y\/64*m<=262144+17*y\/(y=4*z+8192/\9*m<=73727+y)\/(y=4*z+24576/\9*m<=73727+y)\/(y=4*z+16384/\m+15360<=y)\/(y=4*z+16384/\24*m+2049<=11*y)\/(y=4*z+16384/\7*m<=49151+y):=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩ := am9 A B 5 J e jn en gd ed num GA Cz Kl 16384
  (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 obtain⟨M,wm,hb⟩ := f.cTQ
 have pay:=bound M wm
 unfold y z m
 clear*-dy dz pay hb
 rcases hb with h|h|h|h|h|h|h|h|h<;>omega
theorem iAo(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L) :
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=21119\/31744<=y\/4*z+32768<=y\/64*m<=262144+17*y\/(y=4*z+8192/\7*m<=57343+y)\/(y=4*z+24576/\7*m<=57343+y)\/(y=4*z+16384/\m+15360<=y)\/(y=4*z+16384/\24*m+2049<=11*y)\/(y=4*z+16384/\7*m<=49151+y):=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩ := am9 A B 5 J e jn en gd ed num GA Cz Kl 16384
  (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 obtain⟨M,wm,hb⟩ := f.cTR
 have pay:=bound M wm
 unfold y z m
 clear*-dy dz pay hb
 rcases hb with h|h|h|h|h|h|h|h|h<;>omega
theorem iAn(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L) :
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=21119\/31744<=y\/4*z+8192<=y\/64*m<=262144+17*y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩ := am9 A B 5 J e jn en gd ed num GA Cz Kl 16384
  (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 obtain⟨M,wm,hb⟩ := f.cdQ
 have pay:=bound M wm
 unfold y z m
 clear*-dy dz pay hb
 rcases hb with h|h|h|h<;>omega
theorem iIF(A:CQ s p q R T)
    (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
    (J e:K[X])(jn:J≠0)(en:e≠0)
    (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
    (num:2^5*J.natDegree=524288+B.den.natDegree)
    (GA:Finset L) :
    let U:=Kr (C A.eta) B.num B.den
    let y:ℤ:=(U.natDegree:ℤ)
    let z:ℤ:=(B.den.natDegree:ℤ)
    let m:ℤ:=Sw (A.tA B) U GA
    y<=18688\/23936<=y\/64*m<=262144+17*y\/1152*m<=8388608+164*y:=by
  intro U y z m
  obtain⟨S,a,f,dy,dz,bound⟩ := am9 A B 5 J e jn en gd ed num GA Cz Kl 16384
    (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have dh:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
  by_cases lo:S.U.natDegree<=18688
  ·left;unfold y;omega
  right
  by_cases hi:23936<=S.U.natDegree
  ·left;unfold y;omega
  right
  let c:=S.U.natDegree/128
  have top:=f.top
  change S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree) at top
  by_cases plain:S.U.natDegree=128*S.e.natDegree+64
  ·obtain⟨M,wm,hb⟩:=f.fRv
   have pay:=bound M wm
   left;unfold m y;omega
  have eq:c=S.U.natDegree/128:=rfl
  have dc:max S.e.natDegree a.natDegree<=c:=by omega
  rcases fQS.iNR (s:=16*c) (d:=36*c) (m:=4) (r:=9) (t:=8)
    f dh (by decide) dc (by decide) (by decide) (by omega)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) with v|v
  ·have hz:=bound _ (f.witness v)
   left;unfold m y;omega
  have hz:=bound _ (f.witness v)
  right;unfold m y;omega
theorem isU(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^7))(ed:B.den=e^(2^7))
  (num:2^7*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=6144\/8192<=y\/2*m+2480<=y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
  (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases p3:S.U.natDegree<=6144
 ·left;omega
 right
 by_cases EV:8192<=S.U.natDegree
 ·left;omega
 right
 by_cases ep:0<S.e.natDegree
 ·have hi:S.U.natDegree<=7936:=by omega
  by_cases d12:S.U.natDegree<=6400
  ·have v:=bound _ (f.witness (ut4.a2z emb f ep ((28735+148*S.U.natDegree)/512) 12 148 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  by_cases d13:S.U.natDegree<=6912
  ·have v:=bound _ (f.witness (ut4.a2z emb f ep ((28735+155*S.U.natDegree)/512) 13 155 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  by_cases d14:S.U.natDegree<=7424
  ·have v:=bound _ (f.witness (ut4.a2z emb f ep ((28735+162*S.U.natDegree)/512) 14 162 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  have v:=bound _ (f.witness (ut4.a2z emb f ep ((28735+169*S.U.natDegree)/512) 15 169 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
  omega
 have ge:S.e.natDegree=0:=by omega
 by_cases t:S.U.natDegree=6656
 ·have v:=bound _ (f.witness (f.eiG ge t))
  omega
 by_cases t:S.U.natDegree=7168
 ·have v:=bound _ (f.witness (f.eiH ge t))
  omega
 have v:=bound _ (f.witness (f.eiI ge (by omega)))
 omega
namespace aSX
private theorem j1(xs:List BF64) :
 (linear emb xs).map jK=linear ((jK).comp emb) xs:=by
 have e:(mapRingHom jK).comp (C.comp emb)=C.comp ((jK).comp emb):=by ext;simp
 unfold linear
 have h:=bsz (C.comp emb) (mapRingHom jK) xs (Polynomial.X:K[X])
 rw[e] at h
 simpa using h
private theorem aJG{F:Type} [Field F] [CharP F 2]{S:Source F}
    {a b c d A B C D T U:ℕ}(u:abG S a b c d T)(v:abG S A B C D U)
    (m n k r M j q:ℕ)(t:T=2^j*(k+1))(t':U=q*(k+1))(odd:Odd q)
    (p3:n < 2^j)(rp:0 < r)(rl:r<=S.ℓ)
    (high:m*(d+T)+n*(D+U)+k < (M+1)*r)
    (count:(m*c+n*C+k+1)*r < (m+1)*(n+1)*(k+1)):Pb S M:=by
  apply FU u v (flat S) m n 0 k r M rp rl _ (by simpa using high) (by simpa using count)
  rintro⟨i,l,w,x⟩ ⟨i',l',w',x'⟩ eq
  simp only[t,t',mul_zero,add_zero, <- mul_assoc, <- add_mul] at eq
  have ex:=congrArg (fun b:ℕ=>b % (k+1)) eq
  rw [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at ex
  rw [ex] at eq
  replace eq:=Nat.eq_of_mul_eq_mul_right (show 0 < k+1 by omega) (Nat.add_right_cancel eq)
  have K0:l.val*q ≡ l'.val*q [MOD 2^j]:=by
    have e:=congrArg (fun b:ℕ=>b % (2^j)) eq
    rw [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right] at e
    exact e
  have ll:=Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime
    ((Nat.coprime_two_left.mpr odd).pow_left j) K0) (by omega) (by omega)
  rw [ll] at eq
  have ii:=Nat.eq_of_mul_eq_mul_right (by positivity:0 < 2^j) (Nat.add_right_cancel eq)
  ext<;>dsimp only<;>omega
private theorem z4{F:Type} [Field F] [CharP F 2]{S:Source F}{h l p:F[X]}
    (f:Frame S 128 16384 h l p)(hd:h.natDegree=16384)
    (s c:ℕ)(pd:p.natDegree=S.e.natDegree+s)(sp:0 < s)(cc:p.natDegree<=c) :
    abG S 1 0 c 0 16384/\abG S 0 128 0 (128*S.e.natDegree) (128*s):=by
  obtain⟨a,b⟩ := f.u4e hd (by decide) c (by omega)
  have hn:h≠0:=fun hz=>by rw [hz,natDegree_zero] at hd;omega
  have tt:=f.top
  obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
  rw [f.len] at pu pv
  exact⟨⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨h,hn,hd,b⟩⟩,
    ⟨⟨S.e^128,pow_ne_zero _ f.en,by rw [natDegree_pow],pv⟩,
     ⟨S.U,f.un,by omega,pu⟩⟩⟩
set_option maxRecDepth 15000 in
theorem f1I{S:Source K}{p:K[X]}
    (f:Frame S 128 16384 (linear emb Kl) (linear emb Cz) p) :
    ∃ M:ℕ,Witness S M /\
      (S.U.natDegree<=16384\/28672<=S.U.natDegree\/64*M<=262144+17*S.U.natDegree \/
       128*S.e.natDegree+8192<=S.U.natDegree):=by
  let η:=(jK).comp emb
  let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
  have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have XA:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
  have cr:IsCoprime A.U (A.e^A.ℓ):=by
    change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
    rw [<- Polynomial.map_pow];exact f.redU.map (mapRingHom jK)
  let pL:=p.map jK
  have raw:Frame A 128 16384 (linear η Kl) (linear η Cz) pL:=by
    refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,XA,cr,add_linear _ _,add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    ·change S.J.map jK=_;rw [f.ej,Polynomial.map_add,Polynomial.map_mul,j1]
    ·change S.U.map jK=_;rw [f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,j1]
    ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+16384;rw [natDegree_map,natDegree_map,f.jd]
    · change (S.U.map jK).natDegree=max (128*(S.e.map jK).natDegree+128/2) (128*pL.natDegree)
      rw [natDegree_map,natDegree_map,natDegree_map,f.top]
  let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
  have rt:ujy.agz A R:=by
    intro x hx
    obtain⟨u,v⟩ := Finset.mem_filter.mp hx
    have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine⟨v,hu, ?_⟩
    intro ne;obtain⟨b,c,eq⟩ := XA
    have hh:=congrArg (Polynomial.eval x) eq
    simp [eval_add,eval_mul,v,ne] at hh
  have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
  have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
  have hd:(linear η Kl).natDegree=16384:=Kt η Kl 14 (by decide) (by decide+kernel)
  have hdl:(linear η Cz).natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  have S4:IsCoprime pL A.e:=by
    obtain⟨u,v,eq⟩ := XA
    refine⟨u,v+u*linear η Kl, ?_⟩
    rw [raw.ej] at eq;linear_combination eq
  refine⟨R.card, ?_, ?_⟩
  · let Q := ∏ a∈R,(Polynomial.X-C a)
    have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
    have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
    refine⟨1,by decide,Q,qn,by omega, ?_⟩
    intro x hx hu
    have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
    apply(rootMultiplicity_pos qn).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
  · by_cases lo:S.U.natDegree<=16384
    ·exact .inl lo
    right
    by_cases hi:28672<=S.U.natDegree
    ·exact .inl hi
    right
    by_cases gap:128*S.e.natDegree+8192<=S.U.natDegree
    ·exact .inr gap
    left
    rw [<- nd]
    have top:=raw.top
    have z8 (ind:uvA.bXn A.e (A.e*linear η Kl+pL) (linear η Cz)) :
        64*R.card<=262144+17*A.U.natDegree :=
      uvA.bOu raw rt hd ind
    by_cases ple:pL.natDegree<=A.e.natDegree
    ·exact z8 (ML.bGz η raw.en (by omega) (by omega) (by omega) (by omega))
    set c:=A.U.natDegree/128
    set s:=pL.natDegree-A.e.natDegree
    have hs:1<=s/\s < 64/\pL.natDegree=A.e.natDegree+s/\A.U.natDegree=128*A.e.natDegree+128*s:=by omega
    have hc:c<=223:=by omega
    obtain⟨u,v⟩ := z4 raw hd s c hs.2.2.1 hs.1 (by omega)
    by_cases h4:s=8
    · have h:=h4
      have cnt:(8*c+15*0+1023+1)*48 < (8+1)*(15+1)*(1023+1):=by clear*-hc;omega
      have jS:=aJG u v 8 15 1023 48 ((132095+15*A.U.natDegree)/48) 4 (1) rfl (by omega) ⟨0,by omega⟩
        (by decide) (by decide) (by rw [raw.len];decide) (by clear*-hs;omega) cnt
      have rc:=ujy.aju jS rt
      omega
    by_cases h3:s=16\/s=48
    · have h:=h3
      have cnt:(8*c+7*0+2047+1)*36 < (8+1)*(7+1)*(2047+1):=by clear*-hc;omega
      have jS:=aJG u v 8 7 2047 36 ((133119+7*A.U.natDegree)/36) 3 (s/16) rfl (by omega) (by rcases h with h|h<;>[exact⟨0,by omega⟩;exact⟨1,by omega⟩])
        (by decide) (by decide) (by rw [raw.len];decide) (by clear*-hs;omega) cnt
      have rc:=ujy.aju jS rt
      omega
    by_cases h2:s=32
    · have h:=h2
      have cnt:(8*c+3*0+4095+1)*24 < (8+1)*(3+1)*(4095+1):=by clear*-hc;omega
      have jS:=aJG u v 8 3 4095 24 ((135167+3*A.U.natDegree)/24) 2 (1) rfl (by omega) ⟨0,by omega⟩
        (by decide) (by decide) (by rw [raw.len];decide) (by clear*-hs;omega) cnt
      have rc:=ujy.aju jS rt
      omega
    by_cases lt:s < 32
    · by_cases sf:s=4
      ·exact z8 (ML.cRZ η raw.en (by omega) (by omega))
      exact z8 (ML.bGz η raw.en (by omega) (by omega) (by omega) (by omega))
    exact z8 (ML.bYX η raw.en hs.2.2.1 (by omega) (by rintro⟨z,hz⟩;omega))
end aSX
theorem iA9(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L) :
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=16384\/28672<=y\/64*m<=262144+17*y\/4*z+8192<=y:=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩ := am9 A B 5 J e jn en gd ed num GA Cz Kl 16384
  (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 obtain⟨M,wm,hb⟩ := aSX.f1I f
 have pay:=bound M wm
 unfold y z m
 omega
namespace aSX
private theorem z7{F:Type} [Field F] [CharP F 2]{S:Source F}{h l p h' p':F[X]}
    (f:Frame S 128 16384 h l p)(hh':agF h')(ej':S.J=S.e*h'+p')
    (c':ℕ)(cc':max S.e.natDegree p'.natDegree<=c') :
    GQ S 1 0 c' (1:F[X])/\GQ S 1 0 c' h':=by
  have e0:GQ S 1 0 c' (1:F[X]):=by
    refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans cc'), ?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw [map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
  have e1:GQ S 1 0 c' h':=by
    refine⟨OX S.e*C h'-OX p', ?_, ?_⟩
    · apply(natDegree_sub_le _ _).trans
      apply le_trans _ cc'
      exact max_le (natDegree_mul_le.trans (by rw [natDegree_C,add_zero];exact(aev S.e).trans (le_max_left _ _)))
        ((aev p').trans (le_max_right _ _))
    · intro R _ _ σ x y nil hJ hU he
      rw [ej',eval₂_add,eval₂_mul] at hJ
      simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
      change S.e.eval₂ σ x*(h'.eval₂ σ (x+y))=_
      rw [hh' R σ x y]
      linear_combination hJ
  exact⟨e0,e1⟩
private theorem y0{F:Type} [Field F] [CharP F 2](α:F){q:F[X]}(hq:agF q) :
  agF (C α*q):=by
 intro R _ _ σ x y
 rw [eval₂_mul,eval₂_mul,eval₂_mul,eval₂_C,eval₂_C,eval₂_C,hq R σ x y,mul_add]
private theorem y1{F:Type} [Field F] [CharP F 2]{a b:F[X]}(ha:agF a)(hb:agF b) :
  agF (a+b):=by
 intro R _ _ σ x y
 rw [eval₂_add,eval₂_add,eval₂_add,ha R σ x y,hb R σ x y];ring
private theorem w1{F:Type} [Field F] [CharP F 2](η:BF64 →+* F) :
  linear η Kl-(linear η ML.avn)^128 =
   linear η ML.anr+C (η ML.aNL)*linear η Cz+C (η ML.aA8)*linear η ML.ao3:=by
 have h1:Kl=plus (plus (plus ML.anr (scale ML.aNL Cz)) (scale ML.aA8 ML.ao3))
   (shift 7 ML.avn):=by decide+kernel
 have h2:linear η Kl=linear η ML.anr+C (η ML.aNL)*linear η Cz +
   C (η ML.aA8)*linear η ML.ao3+(linear η ML.avn)^128:=by
  let σ:BF64 →+* F[X]:=C.comp η
  change Fq.leval σ Kl Polynomial.X=_
  rw [h1,Fq.afO,Fq.afO,Fq.afO,Fq.amJ,Fq.amJ,Fq.avk]
  rfl
 rw [h2,add_sub_cancel_right]
private theorem H5{F:Type} [Field F] [CharP F 2](η:BF64 →+* F) :
  (linear η ML.avn).natDegree=128/\(linear η ML.avn).leadingCoeff=1:=by
 have hd:(linear η ML.avn).natDegree=128:=Kt η ML.avn 7 (by decide) (by decide+kernel)
 refine⟨hd, ?_⟩
 rw [leadingCoeff,hd,show (128:ℕ)=2^7 by decide,uek]
 have h1:Gg ML.avn 7=1:=by decide+kernel
 rw [h1,map_one]
private theorem w4{F:Type} [Field F] [CharP F 2](η:BF64 →+* F) :
  (linear η ML.avn-Polynomial.X^128).natDegree<=64:=by
 have h1:ML.avn=plus (plus (plus ML.aJ0 (scale ML.aW9 Cz)) (scale ML.a5Q ML.ao3))
   (shift 7 [1]):=by decide+kernel
 have h2:linear η ML.avn-Polynomial.X^128 =
   linear η ML.aJ0+C (η ML.aW9)*linear η Cz+C (η ML.a5Q)*linear η ML.ao3:=by
  let σ:BF64 →+* F[X]:=C.comp η
  have hs:linear η ML.avn=linear η ML.aJ0+C (η ML.aW9)*linear η Cz +
    C (η ML.a5Q)*linear η ML.ao3+Polynomial.X^128:=by
   change Fq.leval σ ML.avn Polynomial.X=_
   rw [h1,Fq.afO,Fq.afO,Fq.afO,Fq.amJ,Fq.amJ,Fq.avk]
   simp [linear,Fq.leval,σ]
  rw [hs,add_sub_cancel_right]
 rw [h2]
 have d1:(linear η ML.aJ0).natDegree<=16:=ujC η ML.aJ0 4 (by decide)
 have d2:(C (η ML.aW9)*linear η Cz).natDegree<=64 :=
  (natDegree_C_mul_le _ _).trans (Kt η Cz 6 unQ.1 unQ.2).le
 have d3:(C (η ML.a5Q)*linear η ML.ao3).natDegree<=32 :=
  (natDegree_C_mul_le _ _).trans (ujC η ML.ao3 5 (by decide))
 exact(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
private theorem p4(η:BF64 →+* L)(A:Source L)(pL T5 Q:L[X])(α:L)
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) pL)
    (R:Finset L)(rt:ujy.agz A R)
    (hdl:(linear η Cz).natDegree=64)(H9:T5.natDegree=128)(hT5def:T5=linear η ML.avn)
    (G0:0 < A.e.natDegree)(hU128:A.U.natDegree=128*A.e.natDegree+16384)
    (hpQ:pL=C α*T5*A.e+Q)(hQ8:Q.natDegree<=A.e.natDegree+8) :
    R.card<=A.U.natDegree-15360:=by
  obtain⟨G,hG⟩ : ∃ q:L[X],q=A.U+C (α^128)*A.e^127*A.J:=⟨_,rfl⟩
  have hGn:G≠0:=by
    intro hGz
    have G6:A.e∣A.U:=by
      refine⟨C (α^128)*A.e^126*A.J, ?_⟩
      have h0:A.U=-(C (α^128)*A.e^127*A.J):=eq_neg_of_add_eq_zero_left (hG ▸ hGz)
      rw [h0,CharTwo.neg_eq];ring
    have J2:A.e∣A.e^A.ℓ:=dvd_pow_self A.e (by rw [raw.len];decide)
    have hu:=raw.redU.isUnit_of_dvd' G6 J2
    have:=natDegree_eq_zero_of_isUnit hu;omega
  have G5 : ∀ x∈R,G.eval x=0:=by
    intro x hx;have:=rt x hx
    rw [hG];simp [eval_add,eval_mul,this.1,this.2.1]
  have K8:G.natDegree<=A.U.natDegree-15360:=by
    have hsp:linear η Kl-T5^128 =
        linear η ML.anr+C (η ML.aNL)*linear η Cz+C (η ML.aA8)*linear η ML.ao3 :=
      hT5def ▸ w1 η
    obtain⟨B,hB⟩ : ∃ q:L[X],q=linear η Kl-T5^128:=⟨_,rfl⟩
    have D9:B.natDegree<=64:=by
      rw [hB,hsp]
      have d1:(linear η ML.anr).natDegree<=16:=ujC η ML.anr 4 (by decide)
      have d2:(C (η ML.aNL)*linear η Cz).natDegree<=64:=(natDegree_C_mul_le _ _).trans hdl.le
      have d3:(C (η ML.aA8)*linear η ML.ao3).natDegree<=32 :=
        (natDegree_C_mul_le _ _).trans (ujC η ML.ao3 5 (by decide))
      exact(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
    have K4:G=(linear η Cz+C (α^128)*B+C (α^128*α)*T5)*A.e^128 +
        Q^128+C (α^128)*A.e^127*Q:=by
      rw [hG,raw.eu,raw.len,raw.ej,hpQ]
      have G8:(C α*T5*A.e+Q)^128=C (α^128)*T5^128*A.e^128+Q^128:=by
        rw [show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_pow,mul_pow, <- map_pow]
      rw [G8,map_mul]
      have G9:linear η Kl=B+T5^128:=by rw [hB];ring
      rw [G9]
      have h2:(2:L[X])=0:=CharTwo.two_eq_zero
      linear_combination C (α^128)*T5^128*A.e^128*h2
    rw [K4]
    have t1:((linear η Cz+C (α^128)*B+C (α^128*α)*T5)*A.e^128).natDegree <=
        128*A.e.natDegree+1024:=by
      have d0:(linear η Cz+C (α^128)*B+C (α^128*α)*T5).natDegree<=128 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
          (max_le (by omega) ((natDegree_C_mul_le _ _).trans (by omega))))
          ((natDegree_C_mul_le _ _).trans (by omega)))
      refine natDegree_mul_le.trans ?_;rw [natDegree_pow];omega
    have t2:(Q^128).natDegree<=128*A.e.natDegree+1024:=by rw [natDegree_pow];omega
    have t3:(C (α^128)*A.e^127*Q).natDegree<=128*A.e.natDegree+1024 :=
      natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans (by rw [natDegree_pow])) le_rfl).trans (by omega))
    exact((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le t1 t2)) t3)).trans (by omega)
  have K9:R.card<=G.natDegree:=by
    by_contra! hlt;exact hGn (ujy.bms G R hlt G5)
  omega
private theorem y3(A:Source L)(R:Finset L)(rt:ujy.agz A R)
    (hlen:A.ℓ=128)(hU128:A.U.natDegree=128*A.e.natDegree+16384)
    (c s':ℕ)
    (m n k r j q:ℕ)(h1:16384=2^j*(k+1))(h2:128*s'=q*(k+1))
    (w6:Odd q)(hn:n < 2^j)(hrp:0 < r)(hrl:r<=128)
    (hcnt:(m*0+n*c+k+1)*r < (m+1)*(n+1)*(k+1))
    (uU:abG A 0 128 0 (128*A.e.natDegree) 16384)
    (vg:abG A 1 128 c (128*A.e.natDegree) (128*s')) :
    R.card<=(m*A.U.natDegree+n*(A.U.natDegree-16384+128*s')+k)/r:=by
  have jS:=aJG uU vg m n k r
    ((m*A.U.natDegree+n*(A.U.natDegree-16384+128*s')+k)/r)
    j q h1 h2 w6 hn hrp (by omega)
    (by
      have heq:128*A.e.natDegree+128*s'=A.U.natDegree-16384+128*s':=by omega
      rw [<- hU128,heq]
      have hdm:=Nat.div_add_mod (m*A.U.natDegree+n*(A.U.natDegree-16384+128*s')+k) r
      have X1:=Nat.mod_lt (m*A.U.natDegree+n*(A.U.natDegree-16384+128*s')+k) hrp
      nlinarith)
    hcnt
  exact ujy.aju jS rt
open ufC
private theorem z3(A:Source L)(en:A.e≠0)(m q:L[X])(sm:aa5 m)(mz:m.coeff 0=0)
    (ej':A.J=A.e*m+q)(hp1_lo:q.natDegree<=A.e.natDegree+8) :
    ∀ i,(Ny i A.J A.e).natDegree<=2*A.e.natDegree+8:=by
    intro i
    have eq:A.J=m*A.e+q:=by rw [ej',mul_comm]
    by_cases v:A.e.natDegree<=q.natDegree
    ·have hh:=umB.bWE sm mz eq v i
     change q.natDegree<=A.e.natDegree+8 at hp1_lo
     omega
    let M:=m+Polynomial.X
    let Q:=q+Polynomial.X*A.e
    have qd:Q.natDegree=1+A.e.natDegree:=by
     have v1:(Polynomial.X*A.e).natDegree=1+A.e.natDegree:=by rw[natDegree_mul X_ne_zero en,natDegree_X]
     unfold Q
     rw[natDegree_add_eq_right_of_natDegree_lt (by omega),v1]
    have MM:aa5 M:=sm.add (u1C (by rw[natDegree_X];decide))
    have MZ:M.coeff 0=0:=by simp[M,coeff_add,mz]
    have eq':A.J=M*A.e+Q:=by
     unfold M Q
     rw[eq]
     linear_combination -CharTwo.add_self_eq_zero (Polynomial.X*A.e)
    have hh:=umB.bWE MM MZ eq' (by omega) i
    omega
private theorem nuB(η:BF64 →+* L)(A:Source L)(pL Q:L[X])(α:L)
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) pL)
    (hpQ:pL=C α*linear η ML.avn*A.e+Q)(hQ8:Q.natDegree<=A.e.natDegree+8) :
    ∀ i,(Ny i A.J A.e).natDegree<=2*A.e.natDegree+8:=by
  refine z3 A raw.en (linear η Kl+C α*linear η ML.avn) Q ?_ ?_ ?_ hQ8
  · apply(ueW η Kl).add
    intro n positive nz
    rw [coeff_C_mul] at nz
    exact ueW η ML.avn n positive (right_ne_zero_of_mul nz)
  · have j0 (v:List BF64):(linear η v).coeff 0=0:=by
      by_contra ne
      obtain⟨j,hj⟩:=usv η v 0 ne
      exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
    simp only[coeff_add,coeff_C_mul,j0,mul_zero,add_zero]
  ·rw [raw.ej,hpQ];ring
set_option maxRecDepth 13000 in
set_option maxHeartbeats 7500000 in
theorem fT3(η:BF64 →+* L)(A:Source L)(pL:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) pL)
    (R:Finset L)(rt:ujy.agz A R)
    (hd:(linear η Kl).natDegree=16384)(hdl:(linear η Cz).natDegree=64)
    (hlo:16384 < A.U.natDegree)(hhi:A.U.natDegree < 30720)
    (c:ℕ)(hcdef:c=A.U.natDegree/128)(hc:128<=c/\c<=239)
    (hp128:pL.natDegree=A.e.natDegree+128)(hU128:A.U.natDegree=128*A.e.natDegree+16384) :
    64*R.card<=262144+17*A.U.natDegree \/
    1152*R.card<=6971392+173*A.U.natDegree \/
    (23296<=A.U.natDegree/\7*R.card<=49151+A.U.natDegree) \/
    R.card<=A.U.natDegree-15360/\(∀ i,(Ny i A.J A.e).natDegree<=2*A.e.natDegree+8):=by
  have p7 (ind:uvA.bXn A.e (A.e*linear η Kl+pL) (linear η Cz)) :=
    uvA.bOu raw rt hd ind
  have G0:0 < A.e.natDegree:=by omega
  obtain⟨T5,hT5def⟩ : ∃ q:L[X],q=linear η ML.avn:=⟨_,rfl⟩
  have hT5:=H5 η
  have H9:T5.natDegree=128:=hT5def ▸ hT5.1
  have Q4:T5.leadingCoeff=1:=hT5def ▸ hT5.2
  have K5:T5≠0:=by intro hz;rw [hz,natDegree_zero] at H9;omega
  obtain⟨α,hα⟩ : ∃ x:L,x=pL.leadingCoeff/A.e.leadingCoeff:=⟨_,rfl⟩
  obtain⟨Q,hQdef⟩ : ∃ q:L[X],q=pL-C α*T5*A.e:=⟨_,rfl⟩
  have hpQ:pL=C α*T5*A.e+Q:=by rw [hQdef];ring
  have K7:Q.natDegree < A.e.natDegree+128:=by
    have K1:(C α*T5*A.e).natDegree<=A.e.natDegree+128 :=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    have dle:Q.natDegree<=A.e.natDegree+128:=by
      rw [hQdef];exact(natDegree_sub_le _ _).trans (max_le (by omega) K1)
    apply lt_of_le_of_ne dle
    intro heq
    have hc0:Q.coeff (A.e.natDegree+128)=0:=by
      rw [hQdef,coeff_sub,mul_assoc,coeff_C_mul,show A.e.natDegree+128=pL.natDegree by omega,
        coeff_natDegree,show pL.natDegree=(T5*A.e).natDegree by rw [natDegree_mul K5 raw.en];omega,
        coeff_natDegree,leadingCoeff_mul,Q4,one_mul,hα,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr raw.en),sub_self]
    rw [<- heq,coeff_natDegree,leadingCoeff_eq_zero] at hc0
    rw [hc0,natDegree_zero] at heq;omega
  by_cases hQ8:Q.natDegree<=A.e.natDegree+8
  · right;right;right
    exact⟨p4 η A pL T5 Q α raw R rt hdl H9 hT5def G0 hU128 hpQ hQ8,
      nuB η A pL Q α raw (hT5def ▸ hpQ) hQ8⟩
  set s':=Q.natDegree-A.e.natDegree
  have hs':9<=s'/\s'<=127/\Q.natDegree=A.e.natDegree+s':=by omega
  by_cases h9b:64 < s' /\ ¬ 16∣s'
  · obtain⟨p1,hp1def⟩ : ∃ q:L[X],q=pL-C α*Polynomial.X^128*A.e:=⟨_,rfl⟩
    have G7:p1=C α*(T5-Polynomial.X^128)*A.e+Q:=by rw [hp1def,hpQ];ring
    have dp1:p1.natDegree=A.e.natDegree+s':=by
      have Q7:(T5-Polynomial.X^128).natDegree<=64:=hT5def ▸ w4 η
      have l:(C α*(T5-Polynomial.X^128)*A.e).natDegree<=A.e.natDegree+64 :=
        natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans Q7) le_rfl).trans (by omega))
      rw [G7,natDegree_add_eq_right_of_natDegree_lt (by omega),hs'.2.2]
    have Q6:A.e*linear η Kl+pL=(A.e*linear η Kl+p1)+C α*Polynomial.X^128*A.e:=by
      rw [hp1def];ring
    have ind:=ML.fEs α (ML.bYX η raw.en dp1 (by omega) h9b.2)
    rw [<- Q6] at ind
    left;exact p7 ind
  by_cases h9ef:(32 < s'/\s' < 64 /\ ¬ 16∣s')\/(8 < s'/\s' < 32 /\ ¬ 4∣s')
  ·left;exact p7 (ML.fPg η α raw.en (hT5def ▸ hpQ) hs'.2.2 h9ef)
  obtain⟨g,hgdef⟩ : ∃ q:L[X],q=C (α^128)*(linear η Kl*A.e^128)+A.U:=⟨_,rfl⟩
  have j4:g.natDegree=128*A.e.natDegree+128*s':=by
    have hsp:linear η Kl-T5^128 =
        linear η ML.anr+C (η ML.aNL)*linear η Cz+C (η ML.aA8)*linear η ML.ao3 :=
      hT5def ▸ w1 η
    obtain⟨B,hB⟩ : ∃ q:L[X],q=linear η Kl-T5^128:=⟨_,rfl⟩
    have D9:B.natDegree<=64:=by
      rw [hB,hsp]
      have d1:(linear η ML.anr).natDegree<=16:=ujC η ML.anr 4 (by decide)
      have d2:(C (η ML.aNL)*linear η Cz).natDegree<=64:=(natDegree_C_mul_le _ _).trans hdl.le
      have d3:(C (η ML.aA8)*linear η ML.ao3).natDegree<=32 :=
        (natDegree_C_mul_le _ _).trans (ujC η ML.ao3 5 (by decide))
      exact(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
    have K6:g=(C (α^128)*B+linear η Cz)*A.e^128+Q^128:=by
      rw [hgdef,raw.eu,raw.len,hpQ]
      have G8:(C α*T5*A.e+Q)^128=C (α^128)*T5^128*A.e^128+Q^128:=by
        rw [show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_pow,mul_pow, <- map_pow]
      rw [G8]
      have G9:linear η Kl=B+T5^128:=by rw [hB];ring
      rw [G9]
      have h2:(2:L[X])=0:=CharTwo.two_eq_zero
      linear_combination C (α^128)*T5^128*A.e^128*h2
    rw [K6]
    have l1:((C (α^128)*B+linear η Cz)*A.e^128).natDegree<=128*A.e.natDegree+64:=by
      have ha0:(C (α^128)*B+linear η Cz).natDegree<=64 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans D9) hdl.le)
      refine natDegree_mul_le.trans ?_;rw [natDegree_pow];omega
    have l2:(Q^128).natDegree=128*A.e.natDegree+128*s':=by rw [natDegree_pow,hs'.2.2];omega
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega),l2]
  have hgn:g≠0:=by intro hz;rw [hz,natDegree_zero] at j4;omega
  obtain⟨p1_c,ph_c⟩ := raw.u4e hd (by decide) c (by omega)
  obtain⟨_,_,pu_c,pv_c⟩ := raw.pack le_rfl
  rw [raw.len] at pu_c pv_c
  have pg0:GQ A 1 128 c (A.e^128):=by
    simpa only [one_mul,mul_zero,add_zero,zero_add] using p1_c.mul pv_c
  have pg1:GQ A 1 128 c g:=by
    rw [hgdef];apply GQ.add
    · apply GQ.scale
      simpa only [mul_zero,add_zero,zero_add] using ph_c.mul pv_c
    ·simpa only [one_mul,mul_zero,add_zero,zero_add] using p1_c.mul pu_c
  obtain⟨vg,_⟩ : ∃ v:abG A 1 128 c (128*A.e.natDegree) (128*s'),True :=
    ⟨⟨⟨A.e^128,pow_ne_zero _ raw.en,by rw [natDegree_pow],pg0⟩,⟨g,hgn,j4,pg1⟩⟩,trivial⟩
  obtain⟨uU,_⟩ : ∃ u:abG A 0 128 0 (128*A.e.natDegree) 16384,True :=
    ⟨⟨⟨A.e^128,pow_ne_zero _ raw.en,by rw [natDegree_pow],pv_c⟩,⟨A.U,raw.un,by omega,pu_c⟩⟩,trivial⟩
  by_cases hs64':s'=64
  · right;left
    obtain⟨h',hh'def⟩ : ∃ q:L[X],q=linear η Kl+C α*T5:=⟨_,rfl⟩
    have hh':agF h':=by rw [hh'def,hT5def];exact y1 raw.high (y0 α (add_linear _ _))
    have ej':A.J=A.e*h'+Q:=by rw [raw.ej,hpQ,hh'def];ring
    set c':=c-64
    have hc':c'<=175:=by omega
    obtain⟨p1',ph'⟩ := z7 raw hh' ej' c' (by omega)
    obtain⟨g',hg'def⟩ : ∃ q:L[X],q=C (α^128)*(h'*A.e^128)+A.U:=⟨_,rfl⟩
    have hg'_deg:g'.natDegree=128*A.e.natDegree+128*s':=by
      have hge:g'=g+C (α^128*α)*T5*A.e^128:=by
        rw [hg'def,hgdef,hh'def,map_mul];ring
      have l2:(C (α^128*α)*T5*A.e^128).natDegree<=128*A.e.natDegree+128 :=
        natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans H9.le) (by rw [natDegree_pow])).trans (by omega))
      rw [hge,natDegree_add_eq_left_of_natDegree_lt (by omega),j4]
    have hg'n:g'≠0:=by intro hz;rw [hz,natDegree_zero] at hg'_deg;omega
    have pg0':GQ A 1 128 c' (A.e^128):=by
      simpa only [one_mul,mul_zero,add_zero,zero_add] using p1'.mul pv_c
    have pg1':GQ A 1 128 c' g':=by
      rw [hg'def];apply GQ.add
      ·apply GQ.scale;simpa only [mul_zero,add_zero,zero_add] using ph'.mul pv_c
      ·simpa only [one_mul,mul_zero,add_zero,zero_add] using p1'.mul pu_c
    obtain⟨vg',_⟩ : ∃ v:abG A 1 128 c' (128*A.e.natDegree) (128*s'),True :=
      ⟨⟨⟨A.e^128,pow_ne_zero _ raw.en,by rw [natDegree_pow],pg0'⟩,⟨g',hg'n,hg'_deg,pg1'⟩⟩,trivial⟩
    have dh':h'.natDegree=16384:=by
      have l:(C α*T5).natDegree<=128:=(natDegree_C_mul_le _ _).trans H9.le
      rw [hh'def];exact(natDegree_add_eq_left_of_natDegree_lt (by omega)).trans hd
    have h'n:h'≠0:=by intro hz;rw [hz,natDegree_zero] at dh';omega
    have uh':abG A 1 0 c' 0 16384 :=
      ⟨⟨1,one_ne_zero,natDegree_one,p1'⟩,⟨h',h'n,dh',ph'⟩⟩
    have inj:Function.Injective (fun z:Fin (4+1)×Fin (1+1)×Fin (0+1)×Fin (45*c'+1) =>
          z.1.val*16384+z.2.1.val*(128*s')+z.2.2.1.val*0+z.2.2.2.val):=by
      have lim:45*c' < 8192:=by omega
      rw [hs64']
      rintro⟨i,l,w,x⟩ ⟨i',l',w',x'⟩ eq
      dsimp only at eq
      have hi:=i.isLt;have hi':=i'.isLt;have hl:=l.isLt;have hl':=l'.isLt
      have hw:=w.isLt;have hw':=w'.isLt;have hx:=x.isLt;have hx':=x'.isLt
      clear*-lim eq hi hi' hl hl' hw hw' hx hx'
      ext<;>dsimp only<;>omega
    have jS:Pb A ((57344+A.U.natDegree+45*c')/9) :=
      FU uh' vg' (flat A) 4 1 0 (45*c') 9 _ (by decide) (by rw [raw.len];decide)
        inj (by clear*-hU128 hs64';omega) (by omega)
    have rc:=ujy.aju jS rt
    clear*-rc hcdef c' hc
    omega
  by_cases h32':32∣s'
  · obtain⟨q32,hq32⟩ := h32'
    have w6:Odd q32:=⟨q32/2,by clear*-hq32 hs' hs64';omega⟩
    have hs'le:s'<=96:=by clear*-hq32 hs';omega
    have hcnt:(34*0+3*c+4095+1)*119 < (34+1)*(3+1)*(4095+1):=by clear*-hc;omega
    have rc:=y3 A R rt raw.len hU128 c s'
      34 3 4095 119 2 q32 rfl (by omega) w6 (by decide) (by decide) (by decide) hcnt uU vg
    left;clear*-rc hlo hhi hs'le;omega
  by_cases h16':16∣s'
  · obtain⟨q16,hq16⟩ := h16'
    have w6:Odd q16:=by
      by_contra ho
      have h2:q16 % 2=0:=by by_contra h;refine ho ⟨q16/2, ?_⟩;omega
      refine h32' ⟨q16/2, ?_⟩;clear*-hq16 h2;omega
    have hs'le:s'<=112:=by clear*-hq16 hs';omega
    have hcnt:(28*0+7*c+2047+1)*127 < (28+1)*(7+1)*(2047+1):=by clear*-hc;omega
    have rc:=y3 A R rt raw.len hU128 c s'
      28 7 2047 127 3 q16 rfl (by omega) w6 (by decide) (by decide) (by decide) hcnt uU vg
    left;clear*-rc hlo hhi hs'le;omega
  by_cases h8':8∣s'
  · obtain⟨q8,hq8⟩ := h8'
    have hs'64:s' < 64:=by by_contra hge;refine h9b ⟨?_,h16'⟩;omega
    have w6:Odd q8:=by
      by_contra ho
      have h2:q8 % 2=0:=by by_contra h;refine ho ⟨q8/2, ?_⟩;omega
      refine h16' ⟨q8/2, ?_⟩;clear*-hq8 h2;omega
    have hs'le:s'<=56:=by clear*-hq8 hs'64;omega
    have hcnt:(38*0+10*c+1023+1)*128 < (38+1)*(10+1)*(1023+1):=by clear*-hc;omega
    have rc:=y3 A R rt raw.len hU128 c s'
      38 10 1023 128 4 q8 rfl (by omega) w6 (by decide) (by decide) (by decide) hcnt uU vg
    left;clear*-rc hlo hhi hs'le;omega
  have hs'32:s' < 32/\4∣s':=by
    have Q5:s' < 64:=by by_contra hge;refine h9b ⟨?_,h16'⟩;omega
    have G1:s' < 32:=by by_contra hge;refine h9ef (.inl ⟨?_,Q5,h16'⟩);omega
    have h4:4∣s':=by by_contra hn4;refine h9ef (.inr ⟨?_,G1,hn4⟩);omega
    exact⟨G1,h4⟩
  obtain⟨q4,hq4⟩ := hs'32.2
  have hs'le:s'<=28:=by clear*-hq4 hs'32;omega
  have w6:Odd q4:=by
    by_contra ho
    have h2:q4 % 2=0:=by by_contra h;refine ho ⟨q4/2, ?_⟩;omega
    refine h8' ⟨q4/2, ?_⟩;clear*-hq4 h2;omega
  obtain⟨h',hh'def⟩ : ∃ q:L[X],q=linear η Kl+C α*T5:=⟨_,rfl⟩
  have hh':agF h':=by rw [hh'def,hT5def];exact y1 raw.high (y0 α (add_linear _ _))
  have ej':A.J=A.e*h'+Q:=by rw [raw.ej,hpQ,hh'def];ring
  set c':=c-96
  have hc':c'<=143:=by omega
  obtain⟨p1',ph'⟩ := z7 raw hh' ej' c' (by omega)
  obtain⟨g',hg'def⟩ : ∃ q:L[X],q=C (α^128)*(h'*A.e^128)+A.U:=⟨_,rfl⟩
  have hg'_deg:g'.natDegree=128*A.e.natDegree+128*s':=by
    have hge:g'=g+C (α^128*α)*T5*A.e^128:=by
      rw [hg'def,hgdef,hh'def,map_mul];ring
    have l2:(C (α^128*α)*T5*A.e^128).natDegree<=128*A.e.natDegree+128 :=
      natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans H9.le) (by rw [natDegree_pow])).trans (by omega))
    rw [hge,natDegree_add_eq_left_of_natDegree_lt (by omega),j4]
  have hg'n:g'≠0:=by intro hz;rw [hz,natDegree_zero] at hg'_deg;omega
  have pg0':GQ A 1 128 c' (A.e^128):=by
    simpa only [one_mul,mul_zero,add_zero,zero_add] using p1'.mul pv_c
  have pg1':GQ A 1 128 c' g':=by
    rw [hg'def];apply GQ.add
    ·apply GQ.scale;simpa only [mul_zero,add_zero,zero_add] using ph'.mul pv_c
    ·simpa only [one_mul,mul_zero,add_zero,zero_add] using p1'.mul pu_c
  obtain⟨vg',_⟩ : ∃ v:abG A 1 128 c' (128*A.e.natDegree) (128*s'),True :=
    ⟨⟨⟨A.e^128,pow_ne_zero _ raw.en,by rw [natDegree_pow],pg0'⟩,⟨g',hg'n,hg'_deg,pg1'⟩⟩,trivial⟩
  have hcnt:(42*0+12*c'+511+1)*128 < (42+1)*(12+1)*(511+1):=by clear*-hc';omega
  have rc:=y3 A R rt raw.len hU128 c' s'
    42 12 511 128 5 q4 rfl (by omega) w6 (by decide) (by decide) (by decide) hcnt uU vg'
  left;clear*-rc hlo hhi hs'le;omega
end aSX
namespace aSX
private def w5:BF64:=Gg (shift 8 Cz) 14
private def w2:List BF64:=(plus (shift 8 Cz) (scale w5 Kl)).take 14
private theorem J4(η:BF64 →+* L) :
  linear η Cz^256=C (η w5)*linear η Kl+linear η w2:=by
 have h:shift 8 Cz=plus (scale w5 Kl) w2:=by decide+kernel
 have eq:=congrArg (fun v=>leval (C.comp η:BF64 →+* L[X]) v Polynomial.X) h
 try dsimp only at eq
 rw [avk,afO,amJ] at eq
 exact eq
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 13000 in
theorem jct(η:BF64 →+* L)(A:Source L)(pL:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) pL)
    (R:Finset L)(rt:ujy.agz A R)
    (hd:(linear η Kl).natDegree=16384)(hdl:(linear η Cz).natDegree=64)
    (hlo:15744 < A.U.natDegree)(hhi:A.U.natDegree < 28672)
    (c:ℕ)(hcdef:c=A.U.natDegree/128)(hc:123<=c/\c<=223)
    (hp64:pL.natDegree=A.e.natDegree+64)(hU64:A.U.natDegree=128*A.e.natDegree+8192)
    (α:L)(Q:L[X])(hp:pL=C α*linear η Cz*A.e+Q)
    (dq:Q.natDegree=A.e.natDegree+48) :
    704*R.card<=2097152+203*A.U.natDegree:=by
  obtain⟨u,v⟩ := z4 raw hd 64 c hp64 (by decide) (by omega)
  obtain⟨a0,ah⟩ := raw.u4e hd (by decide) c (by omega)
  obtain⟨_,_,pu,pv⟩ := raw.pack le_rfl
  rw [raw.len] at pu pv
  let h:=linear η Kl
  let g:=A.U^2+C (α^256*η w5)*(h*A.e^256)
  have pg:GQ A 1 256 c g:=by
    apply GQ.add
    ·simpa only [one_mul,mul_zero,add_zero,zero_add,one_pow] using a0.mul (pu.pow 2)
    · apply GQ.scale
      simpa only [one_mul,mul_zero,add_zero,zero_add,<- pow_mul] using ah.mul (pv.pow 2)
  have p0:GQ A 1 256 c (A.e^256):=by
    simpa only [one_mul,mul_zero,add_zero,zero_add,<- pow_mul] using a0.mul (pv.pow 2)
  have dg:g.natDegree=256*A.e.natDegree+12288:=by
    have eg:g=(linear η Cz^2+C (α^256)*linear η w2)*A.e^256+Q^256:=by
      have ep:pL^256=C (α^256)*(linear η Cz^256)*A.e^256+Q^256:=by
        rw [hp,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow,mul_pow, <- map_pow]
      have hu:A.U^2=linear η Cz^2*A.e^256+pL^256:=by
        rw [raw.eu,raw.len,add_pow_char _ _ 2,mul_pow,<- pow_mul,<- pow_mul]
      unfold g h
      rw [hu,ep,J4 η,map_mul]
      have hz:(2:L[X])=0:=CharTwo.two_eq_zero
      linear_combination C (α^256)*C (η w5)*linear η Kl*A.e^256*hz
    have dd:(linear η Cz^2+C (α^256)*linear η w2).natDegree<=8192:=by
      refine(natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (ujC η w2 13 ?_)))
      ·rw [natDegree_pow,hdl];decide
      ·exact List.length_take_le _ _
    rw [eg,natDegree_add_eq_right_of_natDegree_lt,natDegree_pow]
    ·omega
    · refine lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add dd le_rfl)) ?_
      rw [natDegree_pow,natDegree_pow]
      omega
  have gn:g≠0:=by intro he;rw [he,natDegree_zero] at dg;omega
  have w:abG A 1 256 c (256*A.e.natDegree) 12288 :=
    ⟨⟨_,pow_ne_zero 256 raw.en,by rw [natDegree_pow],p0⟩,⟨_,gn,dg,pg⟩⟩
  have inj:Function.Injective (fun z:Fin (4+1)×Fin (1+1)×Fin (1+1)×Fin (4095+1) =>
      z.1.val*16384+z.2.1.val*(128*64)+z.2.2.1.val*12288+z.2.2.2.val):=by
    clear * -
    rintro⟨i,j,l,x⟩ ⟨i',j',l',x'⟩ eq
    dsimp only at eq
    have hi:=i.isLt;have hi':=i'.isLt;have hj:=j.isLt;have hj':=j'.isLt
    have hl:=l.isLt;have hl':=l'.isLt;have hx:=x.isLt;have hx':=x'.isLt
    have el:l.val=l'.val:=by omega
    rw [el] at eq
    ext<;>dsimp only<;>omega
  have jS:=FU u v w 4 1 1 4095 15 ((65535+3*A.U.natDegree)/15) (by decide)
    (by rw [raw.len];decide) inj (by clear*-hU64;omega) (by clear*-hc;omega)
  have rc:=ujy.aju jS rt
  clear*-rc hlo hhi
  omega
set_option maxHeartbeats 3200000 in
private theorem j5(η:BF64 →+* L)(A:Source L)(pL:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) pL)
    (R:Finset L)(rt:ujy.agz A R)
    (hd:(linear η Kl).natDegree=16384)(hdl:(linear η Cz).natDegree=64)
    (hlo:15744 < A.U.natDegree)(hhi:A.U.natDegree < 28672)
    (c:ℕ)(hcdef:c=A.U.natDegree/128)(hc:123<=c/\c<=223)
    (hp64:pL.natDegree=A.e.natDegree+64)(hU64:A.U.natDegree=128*A.e.natDegree+128*64) :
    704*R.card<=2097152+203*A.U.natDegree \/
    (∃ h q:L[X],agF h/\aa5 h/\h.coeff 0=0/\h.natDegree=16384 /\
      A.J=A.e*h+q/\q.natDegree<=A.e.natDegree+8):=by
  have z6 (α β γ:L)(q:L[X])
      (hp:pL=(C α*linear η Cz+C β*linear η ML.ao3+C γ*linear η ML.anr)*A.e+q)
      (hq:A.e.natDegree+8 < q.natDegree)(hn : ¬ 16∣q.natDegree-A.e.natDegree) :
      704*R.card<=2097152+203*A.U.natDegree:=by
    have use:=uvA.bYt raw rt hd
      (ML.ey3 η raw.en α β γ hp (by omega) (by omega) hn)
    omega
  have dt:(linear η ML.ao3).natDegree=32:=Kt η ML.ao3 5 (by decide) (by decide+kernel)
  have dv:(linear η ML.anr).natDegree=16:=Kt η ML.anr 4 (by decide) (by decide+kernel)
  obtain⟨α,p1,h1,d1⟩ := ML.btQ raw.en hdl (by decide) hp64.le
  by_cases hi:A.e.natDegree+32 < p1.natDegree
  · left
    by_cases eq:p1.natDegree=A.e.natDegree+48
    ·exact jct η A pL raw R rt hd hdl hlo hhi c hcdef hc hp64 hU64 α p1 h1 eq
    apply z6 α 0 0 p1 (by simpa only [map_zero,zero_mul,add_zero] using h1) (by omega)
    rintro⟨n,hn⟩;omega
  obtain⟨β,p2,h2,d2⟩ := ML.btQ raw.en dt (by decide) (not_lt.mp hi)
  by_cases mid:A.e.natDegree+16 < p2.natDegree
  · left
    apply z6 α β 0 p2 (by rw [h1,h2,map_zero];ring) (by omega)
    rintro⟨n,hn⟩;omega
  obtain⟨γ,q,h3,d3⟩ := ML.btQ raw.en dv (by decide) (not_lt.mp mid)
  let k:=C α*linear η Cz+C β*linear η ML.ao3+C γ*linear η ML.anr
  have hp:pL=k*A.e+q:=by unfold k;rw [h1,h2,h3];ring
  rcases lt_or_ge (A.e.natDegree+8) q.natDegree with hq|hq
  · left
    apply z6 α β γ q hp hq
    rintro⟨n,hn⟩;omega
  right
  have ss (x:L)(w:List BF64):aa5 (C x*linear η w):=by
    intro n hn nz
    rw [coeff_C_mul] at nz
    exact ueW η w n hn (right_ne_zero_of_mul nz)
  have j0 (v:List BF64):(linear η v).coeff 0=0:=by
    by_contra ne
    obtain⟨j,hj⟩:=usv η v 0 ne
    exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
  have dk:k.natDegree<=64:=by
    have u:=(natDegree_C_mul_le α _).trans hdl.le
    have v:=(natDegree_C_mul_le β _).trans dt.le
    have w:=(natDegree_C_mul_le γ _).trans dv.le
    exact(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le u (by omega))) (by omega))
  refine⟨linear η Kl+k,q,?_,?_,?_,?_,?_,hq⟩
  · exact y1 raw.high (y1 (y1 (y0 α raw.low)
       (y0 β (add_linear _ _))) (y0 γ (add_linear _ _)))
  ·exact(ueW η Kl).add (((ss α _).add (ss β _)).add (ss γ _))
  ·simp only[k,coeff_add,coeff_C_mul,j0,mul_zero,add_zero]
  ·rw [natDegree_add_eq_left_of_natDegree_lt (by omega),hd]
  ·rw [raw.ej,hp];ring
set_option maxHeartbeats 3200000 in
private theorem D7(η:BF64 →+* L)(A:Source L)(pL:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) pL)
    (R:Finset L)(rt:ujy.agz A R)
    (hd:(linear η Kl).natDegree=16384)(hdl:(linear η Cz).natDegree=64)
    (hlo:16384 < A.U.natDegree)(hhi:A.U.natDegree < 28672)
    (c:ℕ)(hcdef:c=A.U.natDegree/128)(hc:128<=c/\c<=223)
    (hp64:pL.natDegree=A.e.natDegree+64)(hU64:A.U.natDegree=128*A.e.natDegree+128*64) :
    64*R.card<=262144+17*A.U.natDegree \/
    (A.U.natDegree<=23167/\1408*R.card<=10091520+183*A.U.natDegree) \/
    (23168<=A.U.natDegree/\1152*R.card<=8130560+164*A.U.natDegree):=by
  rcases j5 η A pL raw R rt hd hdl (by omega) hhi c hcdef (by omega) hp64 hU64 with h|⟨h',p1,hh',sm,mz,dh',ej',hp1_lo⟩
  ·left;omega
  · have h'n:h'≠0:=by intro hz;rw [hz,natDegree_zero] at dh';omega
    set c':=c-56
    obtain⟨a0,b0⟩ := z7 raw hh' ej' c' (by omega)
    obtain⟨_,v⟩ := z4 raw hd 64 c hp64 (by decide) (by omega)
    have L2 (u':abG A 1 0 c' 0 16384) :
        64*R.card<=262144+17*A.U.natDegree \/
        (A.U.natDegree<=23167/\1408*R.card<=10091520+183*A.U.natDegree) \/
        (23168<=A.U.natDegree/\1152*R.card<=8130560+164*A.U.natDegree):=by
      have inj (m k:ℕ)(hk:k < 8192) :
          Function.Injective (fun z:Fin (m+1)×Fin 2×Fin 1×Fin (k+1) =>
            z.1.val*16384+z.2.1.val*8192+z.2.2.1.val*0+z.2.2.2.val):=by
        rintro⟨i,l,w,x⟩ ⟨i',l',w',x'⟩ eq
        dsimp only at eq
        have hi:=i.isLt;have hi':=i'.isLt;have hl:=l.isLt;have hl':=l'.isLt
        have hw:=w.isLt;have hw':=w'.isLt;have hx:=x.isLt;have hx':=x'.isLt
        ext<;>dsimp only<;>omega
      by_cases lJ:A.U.natDegree<=23167
      · have jS:Pb A ((5*16384+A.U.natDegree+55*c')/11) :=
          FU u' v (flat A) 5 1 0 (55*c') 11 _ (by decide) (by rw [raw.len];decide)
            (by simpa using inj 5 (55*c') (by omega))
            (by omega) (by omega)
        have rc:=ujy.aju jS rt
        right;left;constructor<;>omega
      have jS:Pb A ((4*16384+A.U.natDegree+36*c')/9) :=
        FU u' v (flat A) 4 1 0 (36*c') 9 _ (by decide) (by rw [raw.len];decide)
          (by simpa using inj 4 (36*c') (by omega))
          (by omega) (by omega)
      have rc:=ujy.aju jS rt
      right;right;constructor<;>omega
    exact L2 ⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨h',h'n,dh',b0⟩⟩
end aSX
namespace aSX
set_option maxRecDepth 15000 in
set_option maxHeartbeats 4600000 in
theorem iVL{S:Source K}{p:K[X]}
    (f:Frame S 128 16384 (linear emb Kl) (linear emb Cz) p) :
    ∃ M:ℕ,Witness S M /\
      (S.U.natDegree<=16384\/28672<=S.U.natDegree\/64*M<=262144+17*S.U.natDegree\/1152*M<=6971392+173*S.U.natDegree\/(23296<=S.U.natDegree/\7*M<=49151+S.U.natDegree)\/(S.U.natDegree=128*S.e.natDegree+16384/\M+15360<=S.U.natDegree)\/(S.U.natDegree=128*S.e.natDegree+24576/\9*M<=73727+S.U.natDegree)\/(S.U.natDegree=128*S.e.natDegree+8192/\S.U.natDegree<=23167/\1408*M<=10091520+183*S.U.natDegree)\/(S.U.natDegree=128*S.e.natDegree+8192/\23168<=S.U.natDegree/\1152*M<=8130560+164*S.U.natDegree)):=by
  by_cases short:S.U.natDegree < 128*S.e.natDegree+8192
  · obtain⟨M,hw,hm⟩ := f1I f
    exact⟨M,hw,by omega⟩
  let η:=(jK).comp emb
  let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
  have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have XA:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
  have cr:IsCoprime A.U (A.e^A.ℓ):=by
    change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
    rw [<- Polynomial.map_pow];exact f.redU.map (mapRingHom jK)
  let pL:=p.map jK
  have raw:Frame A 128 16384 (linear η Kl) (linear η Cz) pL:=by
    refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,XA,cr,add_linear _ _,add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    ·change S.J.map jK=_;rw [f.ej,Polynomial.map_add,Polynomial.map_mul,j1]
    ·change S.U.map jK=_;rw [f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,j1]
    ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+16384;rw [natDegree_map,natDegree_map,f.jd]
    · change (S.U.map jK).natDegree=max (128*(S.e.map jK).natDegree+128/2) (128*pL.natDegree)
      rw [natDegree_map,natDegree_map,natDegree_map,f.top]
  let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
  have rt:ujy.agz A R:=by
    intro x hx
    obtain⟨u,v⟩ := Finset.mem_filter.mp hx
    have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine⟨v,hu, ?_⟩
    intro ne;obtain⟨b,c,eq⟩ := XA
    have hh:=congrArg (Polynomial.eval x) eq
    simp [eval_add,eval_mul,v,ne] at hh
  have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
  have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
  have hd:(linear η Kl).natDegree=16384:=Kt η Kl 14 (by decide) (by decide+kernel)
  have hdl:(linear η Cz).natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  have S4:IsCoprime pL A.e:=by
    obtain⟨u,v,eq⟩ := XA
    refine⟨u,v+u*linear η Kl, ?_⟩
    rw [raw.ej] at eq;linear_combination eq
  refine⟨R.card, ?_, ?_⟩
  · let Q := ∏ a∈R,(Polynomial.X-C a)
    have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
    have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
    refine⟨1,by decide,Q,qn,by omega, ?_⟩
    intro x hx hu
    have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
    apply(rootMultiplicity_pos qn).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
  · by_cases lo:S.U.natDegree<=16384
    ·exact .inl lo
    right
    by_cases hi:28672<=S.U.natDegree
    ·exact .inl hi
    right
    have top:=raw.top
    set c:=A.U.natDegree/128
    set s:=pL.natDegree-A.e.natDegree
    have hs:64<=s/\s < 224/\pL.natDegree=A.e.natDegree+s/\A.U.natDegree=128*A.e.natDegree+128*s:=by omega
    have hc:128<=c/\c<=223:=by omega
    by_cases first:s=64
    · have q:=D7 η A pL raw R rt hd hdl (by omega) (by omega) c rfl hc (by omega) (by omega)
      rcases q with h|h|h
      ·left;omega
      ·right;right;right;right;right;left;omega
      ·right;right;right;right;right;right;omega
    by_cases mid:s=128
    · have q:=fT3 η A pL raw R rt hd hdl (by omega) (by omega) c rfl (by omega) (by omega) (by omega)
      rcases q with h|h|h|⟨h,_⟩
      ·left;omega
      ·right;left;omega
      ·right;right;left;omega
      ·right;right;right;left;omega
    obtain⟨u,v⟩ := z4 raw hd s c hs.2.2.1 (by omega) (by omega)
    by_cases last:s=192
    · have cnt:(4*c+1*0+8191+1)*9 < (4+1)*(1+1)*(8191+1):=by clear*-hc;omega
      have jS:=aJG u v 4 1 8191 9 ((73727+A.U.natDegree)/9) 1 3 rfl (by omega) ⟨1,by omega⟩
        (by decide) (by decide) (by rw [raw.len];decide) (by clear*-hs;omega) cnt
      have rc:=ujy.aju jS rt
      right;right;right;right;left;omega
    left
    by_cases Cl : ¬ 16∣s
    · have r:=uvA.bOu raw rt hd (ML.bYX η raw.en hs.2.2.1 (by omega) Cl)
      omega
    push Not at Cl
    obtain⟨q,hq⟩ := Cl
    by_cases hodd:Odd q
    · have cnt:(8*c+7*0+2047+1)*36 < (8+1)*(7+1)*(2047+1):=by clear*-hc;omega
      have jS:=aJG u v 8 7 2047 36 ((133119+7*A.U.natDegree)/36) 3 q rfl (by omega) hodd
        (by decide) (by decide) (by rw [raw.len];decide) (by clear*-hs;omega) cnt
      have rc:=ujy.aju jS rt
      omega
    have ev:q % 2=0:=by by_contra he;exact hodd ⟨q/2,by omega⟩
    have od:Odd (q/2):=⟨q/4,by omega⟩
    have cnt:(8*c+3*0+4095+1)*24 < (8+1)*(3+1)*(4095+1):=by clear*-hc;omega
    have jS:=aJG u v 8 3 4095 24 ((135167+3*A.U.natDegree)/24) 2 (q/2) rfl (by omega) od
      (by decide) (by decide) (by rw [raw.len];decide) (by clear*-hs;omega) cnt
    have rc:=ujy.aju jS rt
    omega
end aSX
theorem irF(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
  (num:2^5*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L) :
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let z:ℤ:=(B.den.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=16384\/28672<=y\/64*m<=262144+17*y\/1152*m<=6971392+173*y\/(23296<=y/\7*m<=49151+y)\/(y=4*z+16384/\m+15360<=y)\/(y=4*z+24576/\9*m<=73727+y)\/(y=4*z+8192/\y<=23167/\1408*m<=10091520+183*y)\/(y=4*z+8192/\23168<=y/\1152*m<=8130560+164*y):=by
 intro U y z m
 obtain⟨S,a,f,dy,dz,bound⟩ := am9 A B 5 J e jn en gd ed num GA Cz Kl 16384
  (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 obtain⟨M,wm,hb⟩ := aSX.iVL f
 have pay:=bound M wm
 unfold y z m
 rcases hb with h | h | h | h | h | h | h | h | h
 ·left;omega
 ·right;left;omega
 ·right;right;left;omega
 ·right;right;right;left;omega
 ·right;right;right;right;left;omega
 ·right;right;right;right;right;left;omega
 ·right;right;right;right;right;right;left;omega
 ·right;right;right;right;right;right;right;left;omega
 ·right;right;right;right;right;right;right;right;omega
section
open ufC
namespace aSX
set_option maxHeartbeats 3500000 in
private theorem h9(η:BF64 →+* L)(A:Source L)(pL:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) pL)
    (R:Finset L)(rt:ujy.agz A R)
    (hd:(linear η Kl).natDegree=16384)(hdl:(linear η Cz).natDegree=64)
    (hlo:15744 < A.U.natDegree)(hhi:A.U.natDegree < 28672)
    (c:ℕ)(hcdef:c=A.U.natDegree/128)(hc:123<=c/\c<=223)
    (hp64:pL.natDegree=A.e.natDegree+64)(hU64:A.U.natDegree=128*A.e.natDegree+128*64) :
    704*R.card<=2097152+203*A.U.natDegree \/
    (∀ i,(Ny i A.J A.e).natDegree<=2*A.e.natDegree+8):=by
  rcases j5 η A pL raw R rt hd hdl hlo hhi c hcdef hc hp64 hU64 with h|⟨m,q,_,sm,mz,_,ej',hp1_lo⟩
  ·exact .inl h
  · right
    exact z3 A raw.en m q sm mz ej' hp1_lo
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3100000 in
theorem aZM{S:Source K}{p:K[X]}
    (f:Frame S 128 16384 (linear emb Kl) (linear emb Cz) p)
    (lo:15744 < S.U.natDegree)(hi:S.U.natDegree < 28672\/(S.U.natDegree=128*S.e.natDegree+16384/\S.U.natDegree < 30720))
    (gap:S.U.natDegree=128*S.e.natDegree+8192\/(S.U.natDegree=128*S.e.natDegree+16384/\24576<S.U.natDegree)) :
    ∃ M:ℕ,Witness S M/\((704*M<=2097152+203*S.U.natDegree\/(S.U.natDegree=128*S.e.natDegree+16384/\64*M<=262144+17*S.U.natDegree)) \/
      ∀ i,(Ny i (S.J.map jK) (S.e.map jK)).natDegree<=2*S.e.natDegree+8):=by
  let η:=(jK).comp emb
  let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
  have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have XA:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
  have cr:IsCoprime A.U (A.e^A.ℓ):=by
    change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
    rw [<- Polynomial.map_pow];exact f.redU.map (mapRingHom jK)
  let pL:=p.map jK
  have raw:Frame A 128 16384 (linear η Kl) (linear η Cz) pL:=by
    refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,XA,cr,add_linear _ _,add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    ·change S.J.map jK=_;rw [f.ej,Polynomial.map_add,Polynomial.map_mul,j1]
    ·change S.U.map jK=_;rw [f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,j1]
    ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+16384;rw [natDegree_map,natDegree_map,f.jd]
    · change (S.U.map jK).natDegree=max (128*(S.e.map jK).natDegree+128/2) (128*pL.natDegree)
      rw [natDegree_map,natDegree_map,natDegree_map,f.top]
  let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
  have rt:ujy.agz A R:=by
    intro x hx
    obtain⟨u,v⟩ := Finset.mem_filter.mp hx
    have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine⟨v,hu, ?_⟩
    intro ne;obtain⟨b,c,eq⟩ := XA
    have hh:=congrArg (Polynomial.eval x) eq
    simp [eval_add,eval_mul,v,ne] at hh
  have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
  have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
  have hd:(linear η Kl).natDegree=16384:=Kt η Kl 14 (by decide) (by decide+kernel)
  have hdl:(linear η Cz).natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  have S4:IsCoprime pL A.e:=by
    obtain⟨u,v,eq⟩ := XA
    refine⟨u,v+u*linear η Kl, ?_⟩
    rw [raw.ej] at eq;linear_combination eq
  refine⟨R.card, ?_, ?_⟩
  · let Q := ∏ a∈R,(Polynomial.X-C a)
    have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
    have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
    refine⟨1,by decide,Q,qn,by omega, ?_⟩
    intro x hx hu
    have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
    apply(rootMultiplicity_pos qn).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
  · have top:=raw.top
    set c:=A.U.natDegree/128
    rcases gap with gap|⟨gap,large⟩
    · rcases h9 η A pL raw R rt hd hdl (by omega) (by omega) c rfl (by omega) (by omega) (by omega) with h|h
      ·left;left;omega
      ·right;rw [<- ne];exact h
    · have jS:=fT3 η A pL raw R rt hd hdl (by omega) (by omega) c rfl (by omega) (by omega) (by omega)
      rcases jS with h|h|h|⟨_,h⟩
      ·left;right;omega
      ·left;right;omega
      ·left;right;omega
      ·right;rw [<- ne];exact h
end aSX
namespace aSX
private theorem j7{s m b:ℕ}(mp:0<m)(l:128+b<=s)(bp:0<b)
    (up:∀ d:ℕ,d<m->d*s+b<=(d+1)*128)
    {i j u v x y:ℕ}(hi:i<=m)(hj:j<=m)(hu:u<=v)(hx:x<128*b)(hy:y<128*b)
    (eq:i*16384+u*(128*s)+x=j*16384+v*(128*s)+y):i=j/\u=v/\x=y:=by
 obtain⟨d,rfl⟩:=Nat.exists_eq_add_of_le hu
 rw[add_mul,show d*(128*s)=128*(d*s) by ring] at eq
 rcases Nat.eq_zero_or_pos d with hz|hz
 ·subst d
  have hb:=up 0 (by omega:0<m)
  simp only[zero_mul] at hb eq
  omega
 have lb:=Nat.mul_le_mul_left d l
 have bd:=Nat.mul_le_mul_right b hz
 rw[mul_add] at lb
 have hdm:d<m:=by omega
 have ub:=up d hdm
 omega
private theorem H2{s c:ℕ}{A:Source L}{R:Finset L}(rt:ujy.agz A R)
    (len:A.ℓ=128)(yhi:A.U.natDegree<23296)(lo:134<=s)(hi:s<=180)(cc:c<=181)
    (top:A.U.natDegree=128*A.e.natDegree+128*s)
    (u:abG A 1 0 c 0 16384)(v:abG A 0 128 0 (128*A.e.natDegree) (128*s)) :
    24*R.card<=135167+3*A.U.natDegree:=by
 have Q9 (m b:ℕ)(mp:0<m)(bp:0<b)(l:128+b<=s)
     (up:∀d:ℕ,d<m->d*s+b<=(d+1)*128) :
     Function.Injective (fun z:Fin (m+1)×Fin (40+1)×Fin (0+1)×Fin (128*b-1+1) =>
       z.1.val*16384+z.2.1.val*(128*s)+z.2.2.1.val*0+z.2.2.2.val):=by
  rintro⟨i,j,w,x⟩ ⟨i',j',w',x'⟩ eq
  simp only[mul_zero,add_zero] at eq
  rcases le_total j.val j'.val with h|h
  ·obtain⟨a,b,c⟩:=j7 mp l bp up (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ i'.isLt) h
     (by omega:x.val<128*b) (by omega:x'.val<128*b) eq
   ext<;>dsimp only<;>omega
  obtain⟨a,b,c⟩:=j7 mp l bp up (Nat.le_of_lt_succ i'.isLt) (Nat.le_of_lt_succ i.isLt) h
    (by omega:x'.val<128*b) (by omega:x.val<128*b) eq.symm
  ext<;>dsimp only<;>omega
 by_cases h:s<=143
 ·have inj:=Q9 9 6 (by decide) (by decide) lo (by
    intro d hd
    have:=Nat.mul_le_mul_left d h
    omega)
  have jS:=FU u v (flat A) 9 40 0 767 128 ((148223+40*A.U.natDegree)/128)
    (by decide) (by omega) inj (by omega) (by clear*-cc;omega)
  have rc:=ujy.aju jS rt
  clear*-rc yhi
  omega
 have inj:=Q9 3 16 (by decide) (by decide) (by omega) (by
    intro d hd
    have:=Nat.mul_le_mul_left d hi
    omega)
 have jS:=FU u v (flat A) 3 40 0 2047 128 ((148223+40*A.U.natDegree)/128)
    (by decide) (by omega) inj (by omega) (by clear*-cc;omega)
 have rc:=ujy.aju jS rt
 clear*-rc yhi
 omega
open ML in
private theorem h6(η:BF64 →+* L){e p q:L[X]}(en:e≠0)(ρ α β γ:L)
    (hp:p=(C ρ*Polynomial.X^128+C α*linear η Cz+C β*linear η ao3+C γ*linear η anr)*e+q)
    {s:ℕ}(hs:q.natDegree=e.natDegree+s)(sp:8<s)(sn:¬16∣s) :
    uvA.dt6 e (e*linear η Kl+p) (linear η Cz):=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=bsQ η
  obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,pc,_,_,_,_,_,_,_,rr,_,te,ve,_,_,ae,be,_⟩:=Hq
  let D:=C (-γ)*c+C ρ*Polynomial.X^128
  have pD:O6 D:=by
    obtain⟨w,hw⟩:=pc
    obtain⟨q1,e1⟩:=IsAlgClosed.exists_pow_nat_eq (-γ) (n:=128) (by decide)
    obtain⟨q2,e2⟩:=IsAlgClosed.exists_pow_nat_eq ρ (n:=128) (by decide)
    refine⟨C q1*w+C q2*Polynomial.X,?_⟩
    unfold D
    rw [show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,show (2:ℕ)^7=128 by decide,
        mul_pow,mul_pow,<-map_pow,<-map_pow,e1,e2,hw]
  have rep:linear η Kl*e+p =
      (C (1+γ)*linear η Kl+C (α-γ*(η aNL))*linear η Cz +
       C (β-γ*(η aA8))*linear η ao3+D)*e+q:=by
    unfold D
    rw [hp,rr,te,ve,ae,be,map_add,map_one,map_sub,map_sub,map_mul,map_mul,map_neg]
    ring
  exact f3t η en q D pD _ _ _ rep hs sp sn
private def w7:BF64:=Gg (sq Kl) 14
private def w9:List BF64:=(plus (sq Kl) (scale w7 Kl)).take 14
private theorem L0(η:BF64 →+* L) :
  (Polynomial.X:L[X])^32768=linear η Kl^2+C (η w7)*linear η Kl+linear η w9:=by
 have h:shift 15 [1]=plus (plus (sq Kl) (scale w7 Kl)) w9:=by decide+kernel
 have eq:=congrArg (fun v=>leval (C.comp η:BF64 →+* L[X]) v Polynomial.X) h
 try dsimp only at eq
 rw[avk,afO,afO,lsq,amJ] at eq
 have one:leval (C.comp η:BF64 →+* L[X]) [1] Polynomial.X=Polynomial.X:=by simp[Fq.leval]
 rw[one] at eq
 exact eq
private theorem p8(η:BF64 →+* L) :
  (Polynomial.X:L[X])^16384=linear η Kl+linear η (Kl.take 14):=by
 have h:shift 14 [1]=plus Kl (Kl.take 14):=by decide+kernel
 have eq:=congrArg (fun v=>leval (C.comp η:BF64 →+* L[X]) v Polynomial.X) h
 try dsimp only at eq
 rw[avk,afO] at eq
 have one:leval (C.comp η:BF64 →+* L[X]) [1] Polynomial.X=Polynomial.X:=by simp[Fq.leval]
 rw[one] at eq
 exact eq
private theorem h8(η:BF64 →+* L)(A:Source L)(p:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) p)
    (R:Finset L)(rt:ujy.agz A R)
    (hd:(linear η Kl).natDegree=16384)(hdl:(linear η Cz).natDegree=64)
    (hi:A.U.natDegree<24576)
    (hp:p.natDegree=A.e.natDegree+128)
    (top:A.U.natDegree=128*A.e.natDegree+16384)
    (α:L)(Q:L[X])(eq:p=C α*Polynomial.X^128*A.e+Q)
    (s:ℕ)(ds:Q.natDegree=A.e.natDegree+s)(hs:64<s)(lt:s<128)(dv:16∣s) :
    24*R.card<=135167+3*A.U.natDegree:=by
  let c:=p.natDegree
  have hc:c<=191:=by unfold c;omega
  obtain⟨a0,ah⟩:=raw.u4e hd (by decide) c (by unfold c;omega)
  obtain⟨_,_,pu,pv⟩:=raw.pack le_rfl
  rw [raw.len] at pu pv
  let g:=A.U+C (α^128)*(linear η Kl*A.e^128)
  have pg:GQ A 1 128 c g:=by
    apply GQ.add
    ·simpa only [one_mul,mul_zero,add_zero,zero_add] using a0.mul pu
    apply GQ.scale
    simpa only [mul_zero,add_zero,zero_add] using ah.mul pv
  have p0:GQ A 1 128 c (A.e^128):=by
    simpa only [one_mul,mul_zero,add_zero,zero_add] using a0.mul pv
  have dg:g.natDegree=128*A.e.natDegree+128*s:=by
    have ep:p^128=C (α^128)*Polynomial.X^16384*A.e^128+Q^128:=by
      rw [eq,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_pow,mul_pow,<-map_pow,<-pow_mul,show (2:ℕ)^7*2^7=16384 by decide]
    have eg:g=(linear η Cz+C (α^128)*linear η (Kl.take 14))*A.e^128+Q^128:=by
      unfold g
      rw [raw.eu,raw.len,ep,p8 η]
      linear_combination C (α^128)*linear η Kl*A.e^128*CharTwo.two_eq_zero (R:=L[X])
    have dd:(linear η Cz+C (α^128)*linear η (Kl.take 14)).natDegree<=8192:=by
      refine(natDegree_add_le _ _).trans (max_le (by omega) ((natDegree_C_mul_le _ _).trans (ujC η _ 13 ?_)))
      exact List.length_take_le _ _
    rw [eg,natDegree_add_eq_right_of_natDegree_lt,natDegree_pow]
    ·omega
    refine lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add dd le_rfl)) ?_
    rw[natDegree_pow,natDegree_pow]
    omega
  have gn:g≠0:=by intro hz;rw[hz,natDegree_zero] at dg;omega
  have v:abG A 1 128 c (128*A.e.natDegree) (128*s):=
    ⟨⟨A.e^128,pow_ne_zero _ raw.en,by rw[natDegree_pow],p0⟩,⟨g,gn,dg,pg⟩⟩
  have u:abG A 0 128 0 (128*A.e.natDegree) 16384:=
    ⟨⟨A.e^128,pow_ne_zero _ raw.en,by rw[natDegree_pow],pv⟩,⟨A.U,raw.un,top,pu⟩⟩
  have Q1:Pb A ((44*A.U.natDegree+4095)/127):=by
    obtain⟨q,hh⟩:=dv
    by_cases even:s=96
    ·exact aJG u v 40 3 4095 127 _ 2 3 rfl (by omega) ⟨1,rfl⟩
       (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by clear*-hc;omega)
    have od:Odd q:=⟨q/2,by clear*-hs lt hh even;omega⟩
    exact aJG u v 37 7 2047 127 _ 3 q rfl (by omega) od
       (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by clear*-hc;omega)
  have rc:=ujy.aju Q1 rt
  clear*-hi rc
  omega
private theorem j2(η:BF64 →+* L)(A:Source L)(p:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) p)
    (R:Finset L)(rt:ujy.agz A R)
    (hd:(linear η Kl).natDegree=16384)(hdl:(linear η Cz).natDegree=64)
    (hi:A.U.natDegree<24576)
    (hp:p.natDegree=A.e.natDegree+128)
    (top:A.U.natDegree=128*A.e.natDegree+16384)
    (α β:L)(Q:L[X])(eq:p=C α*Polynomial.X^128*A.e+(C β*linear η Cz*A.e+Q))
    (ds:Q.natDegree=A.e.natDegree+48):
    24*R.card<=135167+3*A.U.natDegree:=by
  let c:=p.natDegree
  have hc:c<=191:=by unfold c;omega
  obtain⟨a0,ah⟩:=raw.u4e hd (by decide) c (by unfold c;omega)
  obtain⟨_,_,pu,pv⟩:=raw.pack le_rfl
  rw [raw.len] at pu pv
  let h:=linear η Kl
  let g:=A.U^2+C (α^256)*(h^2*A.e^256)+C (α^256*η w7+β^256*η w5)*(h*A.e^256)
  have ph:GQ A 2 0 (2*c) (linear η Kl):=by
    simpa only [mul_one,mul_zero,add_zero,<-two_mul] using ah.mul a0
  have pg:GQ A 2 256 (2*c) g:=by
    apply GQ.add
    ·apply GQ.add
     ·simpa only [one_mul,mul_zero,add_zero,zero_add,one_pow,mul_one] using (a0.pow 2).mul (pu.pow 2)
     apply GQ.scale
     simpa only [one_mul,mul_zero,add_zero,zero_add,mul_one,<-pow_mul] using (ah.pow 2).mul (pv.pow 2)
    apply GQ.scale
    simpa only [mul_zero,add_zero,zero_add,<-pow_mul] using ph.mul (pv.pow 2)
  have p0:GQ A 2 256 (2*c) (A.e^256):=by
    simpa only [one_mul,mul_zero,add_zero,zero_add,one_pow,mul_one,<-pow_mul] using (a0.pow 2).mul (pv.pow 2)
  have dg:g.natDegree=256*A.e.natDegree+12288:=by
    have ep:p^256=C (α^256)*Polynomial.X^32768*A.e^256+(C (β^256)*linear η Cz^256*A.e^256+Q^256):=by
      rw [eq,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
          mul_pow,mul_pow,mul_pow,mul_pow,<-map_pow,<-map_pow,<-pow_mul,show (128:ℕ)*2^8=32768 by decide]
    have hu:A.U^2=linear η Cz^2*A.e^256+p^256:=by
      rw [raw.eu,raw.len,add_pow_char _ _ 2,mul_pow,<-pow_mul,<-pow_mul]
    have eg:g=(linear η Cz^2+C (α^256)*linear η w9+C (β^256)*linear η w2)*A.e^256+Q^256:=by
      unfold g h
      rw [hu,ep,L0 η,J4 η,map_add,map_mul,map_mul]
      have hz:(2:L[X])=0:=CharTwo.two_eq_zero
      linear_combination (C (α^256)*linear η Kl^2*A.e^256+(C (α^256)*C (η w7)+
        C (β^256)*C (η w5))*linear η Kl*A.e^256)*hz
    have dd:(linear η Cz^2+C (α^256)*linear η w9+C (β^256)*linear η w2).natDegree<=8192:=by
      refine(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le ?_ ((natDegree_C_mul_le _ _).trans (ujC η w9 13 ?_))))
        ((natDegree_C_mul_le _ _).trans (ujC η w2 13 ?_)))
      ·rw[natDegree_pow,hdl];decide
      ·exact List.length_take_le _ _
      exact List.length_take_le _ _
    rw [eg,natDegree_add_eq_right_of_natDegree_lt,natDegree_pow]
    ·omega
    refine lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add dd le_rfl)) ?_
    rw[natDegree_pow,natDegree_pow]
    omega
  have gn:g≠0:=by intro hz;rw[hz,natDegree_zero] at dg;omega
  have v:abG A 2 256 (2*c) (256*A.e.natDegree) 12288:=
    ⟨⟨A.e^256,pow_ne_zero _ raw.en,by rw[natDegree_pow],p0⟩,⟨g,gn,dg,pg⟩⟩
  have u:abG A 0 128 0 (128*A.e.natDegree) 16384:=
    ⟨⟨A.e^128,pow_ne_zero _ raw.en,by rw[natDegree_pow],pv⟩,⟨A.U,raw.un,top,pu⟩⟩
  have Q1:Pb A ((44*A.U.natDegree+4095)/127):=
    aJG u v 40 3 4095 127 _ 2 3 rfl rfl ⟨1,rfl⟩
       (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by clear*-hc;omega)
  have rc:=ujy.aju Q1 rt
  clear*-hi rc
  omega
private theorem S6(η:BF64 →+* L)(A:Source L)(p:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) p)
    (R:Finset L)(rt:ujy.agz A R)
    (hd:(linear η Kl).natDegree=16384)(hdl:(linear η Cz).natDegree=64)
    (hi:A.U.natDegree<24576)(hp:p.natDegree=A.e.natDegree+128)
    (top:A.U.natDegree=128*A.e.natDegree+16384):
    24*R.card<=135167+3*A.U.natDegree\/704*R.card<=2097152+203*A.U.natDegree \/
    (∀i,(Ny i A.J A.e).natDegree<=2*A.e.natDegree+8):=by
  have dx:(Polynomial.X^128:L[X]).natDegree=128:=natDegree_X_pow _
  have dt:(linear η ML.ao3).natDegree=32:=Kt η ML.ao3 5 (by decide) (by decide+kernel)
  have dv:(linear η ML.anr).natDegree=16:=Kt η ML.anr 4 (by decide) (by decide+kernel)
  obtain⟨α,q1,h1,d1⟩:=ML.btQ raw.en dx (by decide) hp.le
  have z6 (β γ δ:L)(q:L[X])
      (rep:p=(C α*Polynomial.X^128+C β*linear η Cz+C γ*linear η ML.ao3+C δ*linear η ML.anr)*A.e+q)
      (dq:A.e.natDegree+8<q.natDegree)(hn:¬16∣q.natDegree-A.e.natDegree):
      704*R.card<=2097152+203*A.U.natDegree:=
    uvA.bYt raw rt hd (h6 η raw.en α β γ δ rep (by omega) (by omega) hn)
  by_cases up:A.e.natDegree+64<q1.natDegree
  ·by_cases dv:16∣q1.natDegree-A.e.natDegree
   ·left
    exact h8 η A p raw R rt hd hdl hi hp top α q1 h1 _ (by omega) (by omega) (by omega) dv
   right;left
   apply z6 0 0 0 q1 _ (by omega) dv
   simpa only [map_zero,zero_mul,add_zero] using h1
  obtain⟨β,q2,h2,d2⟩:=ML.btQ raw.en hdl (by decide) (not_lt.mp up)
  by_cases mid:A.e.natDegree+32<q2.natDegree
  ·by_cases eq:q2.natDegree=A.e.natDegree+48
   ·left
    exact j2 η A p raw R rt hd hdl hi hp top α β q2 (by rw[h1,h2]) eq
   right;left
   apply z6 β 0 0 q2 (by rw[h1,h2,map_zero];ring) (by omega)
   rintro⟨n,hn⟩;omega
  obtain⟨γ,q3,h3,d3⟩:=ML.btQ raw.en dt (by decide) (not_lt.mp mid)
  right
  by_cases low:A.e.natDegree+16<q3.natDegree
  ·left
   apply z6 β γ 0 q3 (by rw[h1,h2,h3,map_zero];ring) (by omega)
   rintro⟨n,hn⟩;omega
  obtain⟨δ,q,h4,d4⟩:=ML.btQ raw.en dv (by decide) (not_lt.mp low)
  let k:=C α*Polynomial.X^128+C β*linear η Cz+C γ*linear η ML.ao3+C δ*linear η ML.anr
  have rep:p=k*A.e+q:=by unfold k;rw[h1,h2,h3,h4];ring
  rcases lt_or_ge (A.e.natDegree+8) q.natDegree with high|high
  ·left;apply z6 β γ δ q rep high
   rintro⟨n,hn⟩;omega
  right
  have ss (x:L)(w:List BF64):aa5 (C x*linear η w):=by
    intro n hn nz
    rw [coeff_C_mul] at nz
    exact ueW η w n hn (right_ne_zero_of_mul nz)
  have sx:aa5 (C α*Polynomial.X^128):=by
    intro n _ nz
    refine⟨7,?_⟩
    rw [coeff_C_mul,coeff_X_pow] at nz
    split at nz
    ·omega
    simp only[mul_zero] at nz
    exact(nz rfl).elim
  have j0 (v:List BF64):(linear η v).coeff 0=0:=by
    by_contra ne
    obtain⟨j,hj⟩:=usv η v 0 ne
    exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
  apply z3 A raw.en (linear η Kl+k) q _ _ _ high
  ·exact(ueW η Kl).add (((sx.add (ss β _)).add (ss γ _)).add (ss δ _))
  ·simp [k,coeff_add,coeff_C_mul,j0,coeff_X_pow]
  rw [raw.ej,rep];ring
private theorem L8(η:BF64 →+* L)(A:Source L)(p:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) p)
    (R:Finset L)(rt:ujy.agz A R)
    (hd:(linear η Kl).natDegree=16384)(hdl:(linear η Cz).natDegree=64)
    (lo:15744<A.U.natDegree)(hi:A.U.natDegree<23296\/(A.U.natDegree<24576/\128*A.e.natDegree+8192<A.U.natDegree/\A.U.natDegree<=128*A.e.natDegree+16384))
    (gap:128*A.e.natDegree+1024<A.U.natDegree)(last:A.U.natDegree<128*A.e.natDegree+23168):
    24*R.card<=135167+3*A.U.natDegree \/
    (A.U.natDegree<=128*A.e.natDegree+17024/\704*R.card<=2097152+203*A.U.natDegree) \/
    (A.U.natDegree<=128*A.e.natDegree+16384 /\ ∀i,(Ny i A.J A.e).natDegree<=2*A.e.natDegree+8):=by
  have top:=raw.top
  set c:=A.U.natDegree/128
  set s:=p.natDegree-A.e.natDegree
  have hc:c<=191:=by omega
  have sp:8<s:=by omega
  have sh:s<=191:=by omega
  have hs:p.natDegree=A.e.natDegree+s:=by omega
  have hu:A.U.natDegree=128*A.e.natDegree+128*s:=by omega
  obtain⟨u,v⟩:=z4 raw hd s c hs (by omega) (by omega)
  by_cases h7:134<=s
  ·exact .inl (H2 rt raw.len (by omega) h7 (by omega) (by omega) hu u v)
  by_cases even:¬16∣s
  ·right;left
   exact⟨by omega,uvA.bYt raw rt hd (ML.ey3 η raw.en 0 0 0 (by simp) hs sp even)⟩
  by_cases h64:s=64
  ·rcases h9 η A p raw R rt hd hdl lo (by omega) c rfl (by omega) (by omega) (by omega) with h|h
   ·exact .inr (.inl ⟨by omega,h⟩)
   exact .inr (.inr ⟨by omega,h⟩)
  by_cases h128:s=128
  ·rcases S6 η A p raw R rt hd hdl (by omega) (by omega) (by omega) with h|h|h
   ·exact .inl h
   ·exact .inr (.inl ⟨by omega,h⟩)
   exact .inr (.inr ⟨by omega,h⟩)
  left
  push Not at even
  obtain⟨q,hq⟩:=even
  by_cases hodd:Odd q
  ·have jS:=aJG u v 8 7 2047 36 ((133119+7*A.U.natDegree)/36) 3 q rfl (by omega) hodd
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by clear*-hc;omega)
   have rc:=ujy.aju jS rt
   clear*-rc hi;omega
  have ev:q%2=0:=by by_contra he;exact hodd ⟨q/2,by omega⟩
  have od:Odd (q/2):=⟨q/4,by omega⟩
  have jS:=aJG u v 8 3 4095 24 ((135167+3*A.U.natDegree)/24) 2 (q/2) rfl (by omega) od
    (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by clear*-hc;omega)
  have rc:=ujy.aju jS rt
  clear*-rc;omega
set_option maxRecDepth 12000 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
theorem v813pass{S:Source K}{p:K[X]}
    (f:Frame S 128 16384 (linear emb Kl) (linear emb Cz) p)
    (lo:21503<S.U.natDegree)(hi:S.U.natDegree<33792)
    (gap:128*S.e.natDegree+1023<S.U.natDegree)(last:S.U.natDegree<128*S.e.natDegree+16384):
    ∃M:ℕ,Witness S M/\(1000*M+4050000<=530*S.U.natDegree \/
    (128*S.e.natDegree+1152<=S.U.natDegree/\704*M<=2097152+203*S.U.natDegree) \/
    (S.U.natDegree=128*S.e.natDegree+8192/\13*M<=122879+S.U.natDegree)):=by
  let η:=(jK).comp emb
  let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
  have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have XA:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
  have cr:IsCoprime A.U (A.e^A.ℓ):=by
    change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
    rw [<- Polynomial.map_pow];exact f.redU.map (mapRingHom jK)
  let pL:=p.map jK
  have raw:Frame A 128 16384 (linear η Kl) (linear η Cz) pL:=by
    refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,XA,cr,add_linear _ _,add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    ·change S.J.map jK=_;rw [f.ej,Polynomial.map_add,Polynomial.map_mul,j1]
    ·change S.U.map jK=_;rw [f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,j1]
    ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+16384;rw [natDegree_map,natDegree_map,f.jd]
    · change (S.U.map jK).natDegree=max (128*(S.e.map jK).natDegree+128/2) (128*pL.natDegree)
      rw [natDegree_map,natDegree_map,natDegree_map,f.top]
  let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
  have rt:ujy.agz A R:=by
    intro x hx
    obtain⟨u,v⟩ := Finset.mem_filter.mp hx
    have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine⟨v,hu, ?_⟩
    intro ne;obtain⟨b,c,eq⟩ := XA
    have hh:=congrArg (Polynomial.eval x) eq
    simp [eval_add,eval_mul,v,ne] at hh
  have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
  have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
  have hd:(linear η Kl).natDegree=16384:=Kt η Kl 14 (by decide) (by decide+kernel)
  have hdl:(linear η Cz).natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  have S4:IsCoprime pL A.e:=by
    obtain⟨u,v,eq⟩ := XA
    refine⟨u,v+u*linear η Kl, ?_⟩
    rw [raw.ej] at eq;linear_combination eq
  refine⟨R.card, ?_, ?_⟩
  · let Q := ∏ a∈R,(Polynomial.X-C a)
    have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
    have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
    refine⟨1,by decide,Q,qn,by omega, ?_⟩
    intro x hx hu
    have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
    apply(rootMultiplicity_pos qn).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
  · rw [<-nd,<-ne]
    have top:=raw.top
    set c:=A.U.natDegree/128
    set s:=pL.natDegree-A.e.natDegree
    have hc:c<=263:=by omega
    have sp:8<=s:=by omega
    have sh:s<=127:=by omega
    have hs:pL.natDegree=A.e.natDegree+s:=by omega
    have hu:A.U.natDegree=128*A.e.natDegree+128*s:=by omega
    obtain⟨u,v⟩:=z4 raw hd s c hs (by omega) (by omega)
    by_cases h8:s=8
    ·left
     by_cases v169:c<=169
     ·have e:=ujy.aju (aJG u v 8 15 1023 62 ((132095+15*A.U.natDegree)/62) 4 1 rfl (by omega) (by decide)
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by omega)) rt
      omega
     by_cases v170:c<=170
     ·have e:=ujy.aju (aJG u v 10 15 1023 66 ((164863+15*A.U.natDegree)/66) 4 1 rfl (by omega) (by decide)
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by omega)) rt
      omega
     by_cases v174:c<=174
     ·have e:=ujy.aju (aJG u v 8 15 1023 61 ((132095+15*A.U.natDegree)/61) 4 1 rfl (by omega) (by decide)
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by omega)) rt
      omega
     by_cases v179:c<=179
     ·have e:=ujy.aju (aJG u v 9 15 1023 62 ((148479+15*A.U.natDegree)/62) 4 1 rfl (by omega) (by decide)
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by omega)) rt
      omega
     by_cases v184:c<=184
     ·have e:=ujy.aju (aJG u v 9 15 1023 61 ((148479+15*A.U.natDegree)/61) 4 1 rfl (by omega) (by decide)
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by omega)) rt
      omega
     by_cases v189:c<=189
     ·have e:=ujy.aju (aJG u v 9 15 1023 60 ((148479+15*A.U.natDegree)/60) 4 1 rfl (by omega) (by decide)
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by omega)) rt
      omega
     by_cases v197:c<=197
     ·have e:=ujy.aju (aJG u v 10 15 1023 60 ((164863+15*A.U.natDegree)/60) 4 1 rfl (by omega) (by decide)
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by omega)) rt
      omega
     by_cases v207:c<=207
     ·have e:=ujy.aju (aJG u v 8 15 1023 55 ((132095+15*A.U.natDegree)/55) 4 1 rfl (by omega) (by decide)
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by omega)) rt
      omega
     by_cases v219:c<=219
     ·have e:=ujy.aju (aJG u v 8 15 1023 53 ((132095+15*A.U.natDegree)/53) 4 1 rfl (by omega) (by decide)
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by omega)) rt
      omega
     by_cases v233:c<=233
     ·have e:=ujy.aju (aJG u v 8 15 1023 51 ((132095+15*A.U.natDegree)/51) 4 1 rfl (by omega) (by decide)
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by omega)) rt
      omega
     by_cases v244:c<=244
     ·have e:=ujy.aju (aJG u v 10 15 1023 52 ((164863+15*A.U.natDegree)/52) 4 1 rfl (by omega) (by decide)
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by omega)) rt
      omega
     by_cases v255:c<=255
     ·have e:=ujy.aju (aJG u v 8 15 1023 48 ((132095+15*A.U.natDegree)/48) 4 1 rfl (by omega) (by decide)
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by omega)) rt
      omega
     have e:=ujy.aju (aJG u v 8 15 1023 47 ((132095+15*A.U.natDegree)/47) 4 1 rfl (by omega) (by decide)
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by omega)) rt
     omega
    by_cases even:¬16∣s
    ·right;left
     exact⟨by omega,uvA.bYt raw rt hd (ML.ey3 η raw.en 0 0 0 (by simp) hs (by omega) even)⟩
    by_cases h64:s=64
    ·right;right
     have e:=ujy.aju (aJG u v 7 1 8191 13 ((122879+1*A.U.natDegree)/13) 1 1 rfl (by omega) (by decide)
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by omega)) rt
     omega
    right;left
    refine⟨by omega,?_⟩
    obtain⟨q,hq⟩:=(show 16∣s by omega)
    by_cases hodd:Odd q
    ·have e:=ujy.aju (aJG u v 8 7 2047 35 ((133119+7*A.U.natDegree)/35) 3 q rfl (by omega) hodd
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by omega)) rt
     omega
    have ev:q%2=0:=by by_contra he;exact hodd ⟨q/2,by omega⟩
    have od:Odd (q/2):=⟨q/4,by omega⟩
    have e:=ujy.aju (aJG u v 8 3 4095 22 ((135167+3*A.U.natDegree)/22) 2 (q/2) rfl (by omega) od
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by omega)) rt
    omega
end aSX
theorem full813(A:CQ s p q R T)
 (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
 (J e:K[X])(Jn:J≠0)(en:e≠0)
 (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
 (num:2^5*J.natDegree=524288+B.den.natDegree)
 (GA:Finset L):
 let U:=Kr (C A.eta) B.num B.den
 let y:ℤ:=U.natDegree
 let z:ℤ:=B.den.natDegree
 let j:=DE.Sw (A.tA B) U GA
 y<=21503\/33792<=y\/y<=4*z+1023\/4*z+16384<=y\/1000*j+4050000<=530*y\/(4*z+1152<=y/\704*j<=2097152+203*y)\/(y=4*z+8192/\13*j<=122879+y):=by
 intro U y z j
 by_cases lo:y<=21503
 ·exact .inl lo
 right
 by_cases EV:33792<=y
 ·exact .inl EV
 right
 by_cases gap:y<=4*z+1023
 ·exact .inl gap
 right
 by_cases last:4*z+16384<=y
 ·exact .inl last
 right
 have ld:(linear emb Cz).natDegree=64:=Kt emb Cz 6 unQ.1 unQ.2
 have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 (by decide) (by decide+kernel)
 obtain⟨S,a,f,ej,_,dy,_,dz,bound⟩:=bNk A B 5 J e Jn en gd ed num GA Cz Kl 16384
  (by decide) ld aHq
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change Frame S 128 16384 (linear emb Kl) (linear emb Cz) a at f
 have nd:S.U.natDegree=y:=by unfold y;exact_mod_cast dy
 have j6:z=32*(S.e.natDegree:ℤ):=by unfold z;exact_mod_cast dz
 obtain⟨M,wm,h⟩:=aSX.v813pass f (by omega) (by omega) (by omega) (by omega)
 have jm:j<=M:=bound M wm
 clear*-h jm nd j6
 omega
namespace aSX
theorem iXG{S:Source K}{p:K[X]}
    (f:Frame S 128 16384 (linear emb Kl) (linear emb Cz) p)
    (lo:15744<S.U.natDegree)(hi:S.U.natDegree<23296\/(S.U.natDegree<24576/\128*S.e.natDegree+8192<S.U.natDegree/\S.U.natDegree<=128*S.e.natDegree+16384))
    (gap:128*S.e.natDegree+1024<S.U.natDegree)(last:S.U.natDegree<128*S.e.natDegree+23168):
    ∃M:ℕ,Witness S M/\(24*M<=135167+3*S.U.natDegree \/
    (S.U.natDegree<=128*S.e.natDegree+17024/\704*M<=2097152+203*S.U.natDegree) \/
    (S.U.natDegree<=128*S.e.natDegree+16384 /\ ∀i,(Ny i (S.J.map jK) (S.e.map jK)).natDegree<=2*S.e.natDegree+8)):=by
  let η:=(jK).comp emb
  let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
  have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have XA:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
  have cr:IsCoprime A.U (A.e^A.ℓ):=by
    change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
    rw [<- Polynomial.map_pow];exact f.redU.map (mapRingHom jK)
  let pL:=p.map jK
  have raw:Frame A 128 16384 (linear η Kl) (linear η Cz) pL:=by
    refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,XA,cr,add_linear _ _,add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    ·change S.J.map jK=_;rw [f.ej,Polynomial.map_add,Polynomial.map_mul,j1]
    ·change S.U.map jK=_;rw [f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,j1]
    ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+16384;rw [natDegree_map,natDegree_map,f.jd]
    · change (S.U.map jK).natDegree=max (128*(S.e.map jK).natDegree+128/2) (128*pL.natDegree)
      rw [natDegree_map,natDegree_map,natDegree_map,f.top]
  let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
  have rt:ujy.agz A R:=by
    intro x hx
    obtain⟨u,v⟩ := Finset.mem_filter.mp hx
    have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine⟨v,hu, ?_⟩
    intro ne;obtain⟨b,c,eq⟩ := XA
    have hh:=congrArg (Polynomial.eval x) eq
    simp [eval_add,eval_mul,v,ne] at hh
  have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
  have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
  have hd:(linear η Kl).natDegree=16384:=Kt η Kl 14 (by decide) (by decide+kernel)
  have hdl:(linear η Cz).natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  have S4:IsCoprime pL A.e:=by
    obtain⟨u,v,eq⟩ := XA
    refine⟨u,v+u*linear η Kl, ?_⟩
    rw [raw.ej] at eq;linear_combination eq
  refine⟨R.card, ?_, ?_⟩
  · let Q := ∏ a∈R,(Polynomial.X-C a)
    have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
    have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
    refine⟨1,by decide,Q,qn,by omega, ?_⟩
    intro x hx hu
    have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
    apply(rootMultiplicity_pos qn).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
  · rw [<-nd,<-ne]
    exact L8 η A pL raw R rt hd hdl (by omega) (by omega) (by omega) (by omega)
end aSX
theorem v85full(A:CQ s p q R T)
 (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
 (J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
 (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
 (num:2^5*J.natDegree=524288+B.den.natDegree)
 (GA:Finset L):
 let U:=Kr (C A.eta) B.num B.den
 let y:ℤ:=U.natDegree
 let z:ℤ:=B.den.natDegree
 let j:=DE.Sw (A.tA B) U GA
 let c:=∑ x∈GA,uf0 5 J x
 y<=15744\/(23296<=y/\(24576<=y\/y<=4*z+8192\/4*z+16385<=y))\/y<=4*z+1024\/4*z+23168<=y\/24*j<=135167+3*y\/(y<=4*z+17024/\704*j<=2097152+203*y)\/(y<=4*z+16384/\c<=2*z+256):=by
 intro U y z j c
 by_cases lo:y<=15744
 ·exact .inl lo
 right
 by_cases EV:23296<=y/\(24576<=y\/y<=4*z+8192\/4*z+16385<=y)
 ·exact .inl EV
 right
 by_cases gap:y<=4*z+1024
 ·exact .inl gap
 right
 by_cases last:4*z+23168<=y
 ·exact .inl last
 right
 have ld:(linear emb Cz).natDegree=64:=Kt emb Cz 6 unQ.1 unQ.2
 have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 (by decide) (by decide+kernel)
 obtain⟨S,a,f,ej,_,dy,_,dz,bound⟩:=bNk A B 5 J e Jn en gd ed num GA Cz Kl 16384
  (by decide) ld aHq
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change Frame S 128 16384 (linear emb Kl) (linear emb Cz) a at f
 have de:S.e=e:=by
  have dx:=A.u0d B 5 J e gd ed (linear emb Cz) (linear emb Kl) ld aHq
  change U.natDegree=max (64+4*B.den.natDegree) (128*(J+linear emb Kl*e).natDegree) at dx
  have tt:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  have eq:linear emb Kl*(S.e-e)=J+linear emb Kl*e-a:=by
   rw[<-ej,f.ej]
   linear_combination -(linear emb Kl*e)*CharTwo.two_eq_zero (R:=K[X])
  by_contra ne
  have hn:linear emb Kl≠0:=by intro n;rw[n,natDegree_zero] at hd;omega
  have le:=(natDegree_sub_le (J+linear emb Kl*e) a)
  rw[<-eq,natDegree_mul hn (sub_ne_zero.mpr ne),hd] at le
  unfold y at EV
  omega
 have nd:S.U.natDegree=y:=by unfold y;exact_mod_cast dy
 have j6:z=32*(S.e.natDegree:ℤ):=by unfold z;exact_mod_cast dz
 obtain⟨M,wm,h⟩:=aSX.iXG f (by omega) (by omega) (by omega) (by omega)
 have jm:j<=M:=bound M wm
 rcases h with h|⟨sg,h⟩|⟨sg,h⟩
 ·left;clear*-jm nd h;omega
 ·right;left;clear*-jm nd j6 sg h;omega
 right;right;constructor
 ·clear*-sg j6 nd;omega
 have dh:=h 1
 rw[ej,de] at dh
 rw[de] at j6
 change (e.map jK*hasseDeriv 1 (J.map jK)+J.map jK*hasseDeriv 1 (e.map jK)).natDegree<=_ at dh
 rw[hasseDeriv_one] at dh
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have J0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have e0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have nz:(J.map jK*e.map jK).derivative≠0:=by
  rw[<-Polynomial.map_mul,derivative_map]
  exact(Polynomial.map_ne_zero_iff hjK).mpr df
 have J3:=cNf (J.map jK) (e.map jK) J0 e0 nz GA
 have dc:c<=32*((J.map jK*e.map jK).derivative.natDegree:ℤ):=by
  unfold c uf0
  rw[<- Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left J3 (by norm_num)
 rw[derivative_mul,mul_comm (derivative (J.map jK))] at dc
 clear*-dh dc j6
 omega
theorem iWn(A:CQ s p q R T)
 (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
 (J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
 (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
 (num:2^5*J.natDegree=524288+B.den.natDegree)
 (GA:Finset L):
 let U:=Kr (C A.eta) B.num B.den
 let y:ℤ:=U.natDegree
 let z:ℤ:=B.den.natDegree
 let j:=DE.Sw (A.tA B) U GA
 let c:=∑ x∈GA,uf0 5 J x
 y<=15744\/23296<=y\/y<=4*z+1024\/4*z+23168<=y\/24*j<=135167+3*y\/(y<=4*z+17024/\704*j<=2097152+203*y)\/(y<=4*z+16384/\c<=2*z+256):=by
 intro U y z j c
 have r:=v85full A B J e Jn en df gd ed num GA
 dsimp only at r
 rcases r with r|r|r
 ·exact .inl r
 ·exact .inr (.inl r.1)
 exact .inr (.inr r)
namespace aSX
private theorem G2(η:BF64 →+* L)(A:Source L)(p:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) p)
    (hdl:(linear η Cz).natDegree=64)
    (α:L)(b q:L[X])(sb:aa5 b)(db:b.natDegree<=64)
    (hq:q.natDegree<=A.e.natDegree+8)
    (eq:p=(C α*Polynomial.X^128+b)*A.e+q):
    let h:=linear η Kl+(C α*Polynomial.X^128+b)
    let g:=A.U+C (α^128)*(h*A.e^128)
    g.natDegree<=128*A.e.natDegree+4096\/g.natDegree=128*A.e.natDegree+8192:=by
  intro h g
  let k:=C α*Polynomial.X^128+b
  let W:=linear η Cz+C (α^128)*(linear η (Kl.take 14)+k)+b^128
  have dx:(Polynomial.X^128:L[X]).natDegree=128:=natDegree_X_pow _
  have dk:k.natDegree<=128:=(natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans dx.le) (by omega))
  have sx:aa5 (C α*Polynomial.X^128):=by
    intro n _ nz
    refine⟨7,?_⟩
    rw [coeff_C_mul,coeff_X_pow] at nz
    split at nz
    ·omega
    simp only[mul_zero] at nz
    exact(nz rfl).elim
  have ss:aa5 W:=by
    refine((ueW η Cz).add ?_).add (sb.ad4 7)
    intro i hi ne
    rw [coeff_C_mul] at ne
    exact((ueW η (Kl.take 14)).add (sx.add sb)) i hi (right_ne_zero_of_mul ne)
  have dw:W.natDegree<=8192:=by
    refine(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (by omega) ((natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans
        (max_le (ujC η _ 13 (List.length_take_le _ _)) (by omega)))))) ?_)
    rw [natDegree_pow];omega
  have ep:p^128=(C (α^128)*Polynomial.X^16384+b^128)*A.e^128+q^128:=by
    rw [eq,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_pow,add_pow_char_pow _ _ 2,
      mul_pow,<-map_pow,<-pow_mul,show (2:ℕ)^7*2^7=16384 by decide]
  have eg:g=W*A.e^128+q^128:=by
    unfold g W h k
    rw [raw.eu,raw.len,ep,p8 η]
    linear_combination C (α^128)*linear η Kl*A.e^128*CharTwo.two_eq_zero (R:=L[X])
  rw[eg]
  have ds:(q^128).natDegree<=128*A.e.natDegree+1024:=by rw [natDegree_pow];omega
  by_cases dl:W.natDegree<=4096
  ·left
   exact(natDegree_add_le _ _).trans (max_le
     (natDegree_mul_le.trans (by rw[natDegree_pow];omega)) (by omega))
  have wn:W≠0:=by intro z;rw[z,natDegree_zero] at dl;omega
  obtain⟨j,hj⟩:=ss W.natDegree (by omega)
    (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr wn)
  have dj:j=13:=by
    by_cases p3:j<=12
    ·have le:(2:ℕ)^j<=2^12:=Nat.pow_le_pow_right (by decide) p3
     omega
    by_contra nn
    have le:(2:ℕ)^14<=2^j:=Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [dj] at hj
  have dg:(W*A.e^128).natDegree=128*A.e.natDegree+8192:=by
    rw [natDegree_mul wn (pow_ne_zero _ raw.en),natDegree_pow];omega
  exact .inr ((natDegree_add_eq_left_of_natDegree_lt (by omega)).trans dg)
private theorem D5(η:BF64 →+* L)(A:Source L)(p:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) p)
    (R:Finset L)(rt:ujy.agz A R)
    (hi:A.U.natDegree<23296)
    (top:A.U.natDegree=128*A.e.natDegree+16384)
    (α:L)(h q:L[X])(hh:agF h)(dh:h.natDegree=16384)
    (ej:A.J=A.e*h+q)(hq:q.natDegree<=A.e.natDegree+8)
    (dg:(A.U+C (α^128)*(h*A.e^128)).natDegree=128*A.e.natDegree+8192):
    1920*R.card<=11788288+248*A.U.natDegree:=by
  let c:=A.e.natDegree+8
  have hc:c<=61:=by unfold c;omega
  obtain⟨a0,ah⟩:=z7 raw hh ej c (by unfold c;omega)
  obtain⟨_,_,pu,pv⟩:=raw.pack le_rfl
  rw [raw.len] at pu pv
  let g:=A.U+C (α^128)*(h*A.e^128)
  change g.natDegree=_ at dg
  have pg:GQ A 1 128 c g:=by
    apply GQ.add
    ·simpa only [one_mul,mul_zero,add_zero,zero_add] using a0.mul pu
    apply GQ.scale
    simpa only [mul_zero,add_zero,zero_add] using ah.mul pv
  have p0:GQ A 1 128 c (A.e^128):=by
    simpa only [one_mul,mul_zero,add_zero,zero_add] using a0.mul pv
  have gn:g≠0:=by intro z;rw[z,natDegree_zero] at dg;omega
  have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have u:abG A 1 0 c 0 16384:=⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨h,hn,dh,ah⟩⟩
  have v:abG A 1 128 c (128*A.e.natDegree) 8192:=
    ⟨⟨A.e^128,pow_ne_zero _ raw.en,by rw[natDegree_pow],p0⟩,⟨g,gn,dg,pg⟩⟩
  have inj:Function.Injective (fun z:Fin (7+1)×Fin (1+1)×Fin (0+1)×Fin (120*c+1) =>
      z.1.val*16384+z.2.1.val*8192+z.2.2.1.val*0+z.2.2.2.val):=by
    rintro⟨i,l,w,x⟩ ⟨i',l',w',x'⟩ eq
    dsimp only at eq
    have hi:=i.isLt;have hi':=i'.isLt;have hl:=l.isLt;have hl':=l'.isLt
    have hw:=w.isLt;have hw':=w'.isLt;have hx:=x.isLt;have hx':=x'.isLt
    clear*-hc eq hi hi' hl hl' hw hw' hx hx'
    ext<;>dsimp only<;>omega
  have jS:Pb A ((106496+A.U.natDegree+120*c)/15):=
    FU u v (flat A) 7 1 0 (120*c) 15 _ (by decide) (by rw[raw.len];decide)
      inj (by clear*-top;omega) (by omega)
  have rc:=ujy.aju jS rt
  clear*-rc top c
  unfold c at rc
  omega
private theorem L4(η:BF64 →+* L)(A:Source L)(p:L[X])
  (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) p)
  (R:Finset L)(rt:ujy.agz A R)
  (top:A.U.natDegree=128*A.e.natDegree+16384)(ep:0<A.e.natDegree)
  (α:L)(h q:L[X])(ej:A.J=A.e*h+q)(hq:q.natDegree<=A.e.natDegree+8)
  (dg:(A.U+C (α^128)*(h*A.e^128)).natDegree<=128*A.e.natDegree+4096):
  R.card+12288<=A.U.natDegree:=by
 obtain⟨G,hG⟩ : ∃ q:L[X],q=A.U+C (α^128)*A.e^127*A.J:=⟨_,rfl⟩
 have hGn:G≠0:=by
  intro hGz
  have G6:A.e∣A.U:=by
   refine⟨C (α^128)*A.e^126*A.J, ?_⟩
   have h0:A.U=-(C (α^128)*A.e^127*A.J):=eq_neg_of_add_eq_zero_left (hG ▸ hGz)
   rw [h0,CharTwo.neg_eq];ring
  have J2:A.e∣A.e^A.ℓ:=dvd_pow_self A.e (by rw [raw.len];decide)
  have hu:=raw.redU.isUnit_of_dvd' G6 J2
  have:=natDegree_eq_zero_of_isUnit hu;omega
 have G5 : ∀ x∈R,G.eval x=0:=by
  intro x hx;have:=rt x hx
  rw [hG];simp [eval_add,eval_mul,this.1,this.2.1]
 have eq:G=A.U+C (α^128)*(h*A.e^128)+C (α^128)*A.e^127*q:=by
  rw [hG,ej];ring
 have d:(C (α^128)*A.e^127*q).natDegree<=128*A.e.natDegree+8:=
  natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) hq).trans (by rw[natDegree_pow];omega))
 have dd:G.natDegree<=128*A.e.natDegree+4096:=by
  rw[eq];exact(natDegree_add_le _ _).trans (max_le dg (by omega))
 have hr:R.card<=G.natDegree:=by
  by_contra! hlt;exact hGn (ujy.bms G R hlt G5)
 omega
private theorem H8(η:BF64 →+* L)(A:Source L)(p:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) p)
    (R:Finset L)(rt:ujy.agz A R)
    (hd:(linear η Kl).natDegree=16384)(hdl:(linear η Cz).natDegree=64)
    (hi:A.U.natDegree<23296)(top:A.U.natDegree=128*A.e.natDegree+16384)
    (ep:0<A.e.natDegree)(α β γ δ:L)(q:L[X])
    (rep:p=(C α*Polynomial.X^128+C β*linear η Cz+C γ*linear η ML.ao3+C δ*linear η ML.anr)*A.e+q)
    (hq:q.natDegree<=A.e.natDegree+8):
    R.card+12288<=A.U.natDegree\/1920*R.card<=11788288+248*A.U.natDegree:=by
  let b:=C β*linear η Cz+C γ*linear η ML.ao3+C δ*linear η ML.anr
  let k:=C α*Polynomial.X^128+b
  let h:=linear η Kl+k
  have eq:p=k*A.e+q:=by unfold k b;rw[rep];ring
  have ej:A.J=A.e*h+q:=by unfold h;rw[raw.ej,eq];ring
  have ss (x:L)(w:List BF64):aa5 (C x*linear η w):=by
    intro n hn nz
    rw [coeff_C_mul] at nz
    exact ueW η w n hn (right_ne_zero_of_mul nz)
  have sb:aa5 b:=((ss β _).add (ss γ _)).add (ss δ _)
  have db:b.natDegree<=64:=by
    refine(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans hdl.le)
        ((natDegree_C_mul_le _ _).trans (ujC η _ 6 (by decide)))))
      ((natDegree_C_mul_le _ _).trans (ujC η _ 6 (by decide))))
  rcases G2 η A p raw hdl α b q sb db hq eq with dg|dg
  ·exact .inl (L4 η A p raw R rt top ep α h q ej hq dg)
  have dh:h.natDegree=16384:=by
    have dk:k.natDegree<=128:=(natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le) (by omega))
    unfold h
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega),hd]
  have xp:agF (Polynomial.X^128:L[X]):=by
    have hx:linear η (shift 7 [1])=Polynomial.X^128:=by
      change Fq.leval (C.comp η:BF64 →+* L[X]) (shift 7 [1]) Polynomial.X=_
      rw[Fq.avk]
      simp [Fq.leval]
    rw [<-hx];exact add_linear _ _
  have ab:agF b:=y1
    (y1 (y0 β raw.low) (y0 γ (add_linear _ _)))
    (y0 δ (add_linear _ _))
  have hh:agF h:=y1 raw.high (y1 (y0 α xp) ab)
  exact .inr (D5 η A p raw R rt hi top α h q hh dh ej hq dg)
private theorem S5(η:BF64 →+* L)(A:Source L)(p:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) p)
    (R:Finset L)(rt:ujy.agz A R)
    (hd:(linear η Kl).natDegree=16384)(hdl:(linear η Cz).natDegree=64)
    (hi:A.U.natDegree<23296)(hp:p.natDegree=A.e.natDegree+128)
    (top:A.U.natDegree=128*A.e.natDegree+16384):
    24*R.card<=135167+3*A.U.natDegree\/704*R.card<=2097152+203*A.U.natDegree \/
    (R.card+12288<=A.U.natDegree\/1920*R.card<=11788288+248*A.U.natDegree \/
    (A.U.natDegree=16384 /\ ∀i,(Ny i A.J A.e).natDegree<=2*A.e.natDegree+8)):=by
  have dx:(Polynomial.X^128:L[X]).natDegree=128:=natDegree_X_pow _
  have dt:(linear η ML.ao3).natDegree=32:=Kt η ML.ao3 5 (by decide) (by decide+kernel)
  have dv:(linear η ML.anr).natDegree=16:=Kt η ML.anr 4 (by decide) (by decide+kernel)
  obtain⟨α,q1,h1,d1⟩:=ML.btQ raw.en dx (by decide) hp.le
  have z6 (β γ δ:L)(q:L[X])
      (rep:p=(C α*Polynomial.X^128+C β*linear η Cz+C γ*linear η ML.ao3+C δ*linear η ML.anr)*A.e+q)
      (dq:A.e.natDegree+8<q.natDegree)(hn:¬16∣q.natDegree-A.e.natDegree):
      704*R.card<=2097152+203*A.U.natDegree:=
    uvA.bYt raw rt hd (h6 η raw.en α β γ δ rep (by omega) (by omega) hn)
  by_cases up:A.e.natDegree+64<q1.natDegree
  ·by_cases dv:16∣q1.natDegree-A.e.natDegree
   ·left
    exact h8 η A p raw R rt hd hdl (by omega) hp top α q1 h1 _ (by omega) (by omega) (by omega) dv
   right;left
   apply z6 0 0 0 q1 _ (by omega) dv
   simpa only [map_zero,zero_mul,add_zero] using h1
  obtain⟨β,q2,h2,d2⟩:=ML.btQ raw.en hdl (by decide) (not_lt.mp up)
  by_cases mid:A.e.natDegree+32<q2.natDegree
  ·by_cases eq:q2.natDegree=A.e.natDegree+48
   ·left
    exact j2 η A p raw R rt hd hdl (by omega) hp top α β q2 (by rw[h1,h2]) eq
   right;left
   apply z6 β 0 0 q2 (by rw[h1,h2,map_zero];ring) (by omega)
   rintro⟨n,hn⟩;omega
  obtain⟨γ,q3,h3,d3⟩:=ML.btQ raw.en dt (by decide) (not_lt.mp mid)
  right
  by_cases low:A.e.natDegree+16<q3.natDegree
  ·left
   apply z6 β γ 0 q3 (by rw[h1,h2,h3,map_zero];ring) (by omega)
   rintro⟨n,hn⟩;omega
  obtain⟨δ,q,h4,d4⟩:=ML.btQ raw.en dv (by decide) (not_lt.mp low)
  let k:=C α*Polynomial.X^128+C β*linear η Cz+C γ*linear η ML.ao3+C δ*linear η ML.anr
  have rep:p=k*A.e+q:=by unfold k;rw[h1,h2,h3,h4];ring
  rcases lt_or_ge (A.e.natDegree+8) q.natDegree with high|high
  ·left;apply z6 β γ δ q rep high
   rintro⟨n,hn⟩;omega
  right
  by_cases ep:0<A.e.natDegree
  ·rcases H8 η A p raw R rt hd hdl hi top ep α β γ δ q rep high with h|h
   ·exact .inl h
   exact .inr (.inl h)
  right;right;refine⟨by omega,?_⟩
  have ss (x:L)(w:List BF64):aa5 (C x*linear η w):=by
    intro n hn nz
    rw [coeff_C_mul] at nz
    exact ueW η w n hn (right_ne_zero_of_mul nz)
  have sx:aa5 (C α*Polynomial.X^128):=by
    intro n _ nz
    refine⟨7,?_⟩
    rw [coeff_C_mul,coeff_X_pow] at nz
    split at nz
    ·omega
    simp only[mul_zero] at nz
    exact(nz rfl).elim
  have j0 (v:List BF64):(linear η v).coeff 0=0:=by
    by_contra ne
    obtain⟨j,hj⟩:=usv η v 0 ne
    exact(pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
  apply z3 A raw.en (linear η Kl+k) q _ _ _ high
  ·exact(ueW η Kl).add (((sx.add (ss β _)).add (ss γ _)).add (ss δ _))
  ·simp [k,coeff_add,coeff_C_mul,j0,coeff_X_pow]
  rw [raw.ej,rep];ring
private theorem D8(η:BF64 →+* L)(A:Source L)(p:L[X])
  (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) p)
  (R:Finset L)(rt:ujy.agz A R)(D6:77<=A.e.natDegree)
  (lim:A.e.natDegree<118)(dy:A.U.natDegree=128*A.e.natDegree+8192)
  (m q:L[X])(am:agF m)(dm:m.natDegree=16384)
  (eq:A.J=A.e*m+q)(dq:q.natDegree<=A.e.natDegree+8) :
  192*R.card<=502400+67*A.U.natDegree:=by
 obtain⟨a,b,hq,db⟩:=ML.btQ raw.en (natDegree_X_pow (R:=L) 8) (by decide) dq
 let n:=m+C a*Polynomial.X^8
 have ax:agF (Polynomial.X^8:L[X]):=by
  intro Ef326 _ _ σ x y
  rw[eval₂_pow,eval₂_pow,eval₂_pow,eval₂_X,eval₂_X,eval₂_X,
   show (8:ℕ)=2^3 by decide,add_pow_char_pow _ _ 2]
 have an:agF n:=y1 am (y0 a ax)
 have ej:A.J=A.e*n+b:=by unfold n;rw[eq,hq];ring
 have dn:n.natDegree=16384:=by
  have d:=(natDegree_C_mul_le a (Polynomial.X^8:L[X])).trans (natDegree_X_pow 8).le
  unfold n;rw[natDegree_add_eq_left_of_natDegree_lt (by omega),dm]
 have low:(linear η Cz).coeff 1≠0:=by
  have hit:(linear η Cz).coeff 1=η (Gg Cz 0):=uek η Cz 0
  rw[hit]
  exact(map_ne_zero η).mpr (by decide+kernel)
 have pack:=z7 raw an ej (A.e.natDegree+7) (by omega)
 exact uvA.iOW raw rt an (q:=b) (by rw[ej,mul_comm A.e n]) low dn (by omega) D6 lim dy pack
private theorem L7(η:BF64 →+* L)(A:Source L)(p:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) p)
    (R:Finset L)(rt:ujy.agz A R)
    (hd:(linear η Kl).natDegree=16384)(hdl:(linear η Cz).natDegree=64)
    (lo:15744<A.U.natDegree)(hi:A.U.natDegree<23296)
    (gap:128*A.e.natDegree+1024<A.U.natDegree)(last:A.U.natDegree<128*A.e.natDegree+23168):
    24*R.card<=135167+3*A.U.natDegree \/
    (A.U.natDegree<=128*A.e.natDegree+17024/\704*R.card<=2097152+203*A.U.natDegree) \/
    (A.U.natDegree=128*A.e.natDegree+8192/\((A.U.natDegree<=17920 /\ ∀i,(Ny i A.J A.e).natDegree<=2*A.e.natDegree+8)\/192*R.card<=502400+67*A.U.natDegree)) \/
    (A.U.natDegree=128*A.e.natDegree+16384/\(R.card+12288<=A.U.natDegree\/1920*R.card<=11788288+248*A.U.natDegree \/
    (A.U.natDegree=16384 /\ ∀i,(Ny i A.J A.e).natDegree<=2*A.e.natDegree+8))):=by
  have top:=raw.top
  set c:=A.U.natDegree/128
  set s:=p.natDegree-A.e.natDegree
  have hc:c<=181:=by omega
  have sp:8<s:=by omega
  have sh:s<=180:=by omega
  have hs:p.natDegree=A.e.natDegree+s:=by omega
  have hu:A.U.natDegree=128*A.e.natDegree+128*s:=by omega
  obtain⟨u,v⟩:=z4 raw hd s c hs (by omega) (by omega)
  by_cases h7:134<=s
  ·exact .inl (H2 rt raw.len hi h7 sh hc hu u v)
  by_cases even:¬16∣s
  ·right;left
   exact⟨by omega,uvA.bYt raw rt hd (ML.ey3 η raw.en 0 0 0 (by simp) hs sp even)⟩
  by_cases h64:s=64
  ·rcases j5 η A p raw R rt hd hdl lo (by omega) c rfl (by omega)
      (by omega) (by omega) with h|⟨m,q,am,sm,mz,dm,eq,dq⟩
   ·exact .inr (.inl ⟨by omega,h⟩)
   right;right;left;refine⟨by omega,?_⟩
   by_cases D6:77<=A.e.natDegree
   ·exact .inr (D8 η A p raw R rt D6 (by omega) (by omega) m q am dm eq dq)
   exact .inl ⟨by omega,z3 A raw.en m q sm mz eq dq⟩
  by_cases h128:s=128
  ·rcases S5 η A p raw R rt hd hdl hi (by omega) (by omega) with h|h|h
   ·exact .inl h
   ·exact .inr (.inl ⟨by omega,h⟩)
   exact .inr (.inr (.inr ⟨by omega,h⟩))
  left
  push Not at even
  obtain⟨q,hq⟩:=even
  by_cases hodd:Odd q
  ·have jS:=aJG u v 8 7 2047 36 ((133119+7*A.U.natDegree)/36) 3 q rfl (by omega) hodd
      (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by clear*-hc;omega)
   have rc:=ujy.aju jS rt
   clear*-rc hi;omega
  have ev:q%2=0:=by by_contra he;exact hodd ⟨q/2,by omega⟩
  have od:Odd (q/2):=⟨q/4,by omega⟩
  have jS:=aJG u v 8 3 4095 24 ((135167+3*A.U.natDegree)/24) 2 (q/2) rfl (by omega) od
    (by decide) (by decide) (by rw[raw.len];decide) (by omega) (by clear*-hc;omega)
  have rc:=ujy.aju jS rt
  clear*-rc;omega
set_option maxRecDepth 12000 in
theorem iXF{S:Source K}{p:K[X]}
    (f:Frame S 128 16384 (linear emb Kl) (linear emb Cz) p)
    (lo:15744<S.U.natDegree)(hi:S.U.natDegree<23296)
    (gap:128*S.e.natDegree+1024<S.U.natDegree)(last:S.U.natDegree<128*S.e.natDegree+23168):
    ∃M:ℕ,Witness S M/\(24*M<=135167+3*S.U.natDegree \/
    (S.U.natDegree<=128*S.e.natDegree+17024/\704*M<=2097152+203*S.U.natDegree) \/
    (S.U.natDegree=128*S.e.natDegree+8192/\((S.U.natDegree<=17920 /\ ∀i,(Ny i (S.J.map jK) (S.e.map jK)).natDegree<=2*S.e.natDegree+8)\/192*M<=502400+67*S.U.natDegree)) \/
    (S.U.natDegree=128*S.e.natDegree+16384/\(M+12288<=S.U.natDegree\/1920*M<=11788288+248*S.U.natDegree \/
    (S.U.natDegree=16384 /\ ∀i,(Ny i (S.J.map jK) (S.e.map jK)).natDegree<=2*S.e.natDegree+8)))):=by
  let η:=(jK).comp emb
  let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
  have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have XA:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
  have cr:IsCoprime A.U (A.e^A.ℓ):=by
    change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
    rw [<- Polynomial.map_pow];exact f.redU.map (mapRingHom jK)
  let pL:=p.map jK
  have raw:Frame A 128 16384 (linear η Kl) (linear η Cz) pL:=by
    refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,XA,cr,add_linear _ _,add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    ·change S.J.map jK=_;rw [f.ej,Polynomial.map_add,Polynomial.map_mul,j1]
    ·change S.U.map jK=_;rw [f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,j1]
    ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+16384;rw [natDegree_map,natDegree_map,f.jd]
    · change (S.U.map jK).natDegree=max (128*(S.e.map jK).natDegree+128/2) (128*pL.natDegree)
      rw [natDegree_map,natDegree_map,natDegree_map,f.top]
  let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
  have rt:ujy.agz A R:=by
    intro x hx
    obtain⟨u,v⟩ := Finset.mem_filter.mp hx
    have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine⟨v,hu, ?_⟩
    intro ne;obtain⟨b,c,eq⟩ := XA
    have hh:=congrArg (Polynomial.eval x) eq
    simp [eval_add,eval_mul,v,ne] at hh
  have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
  have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
  have hd:(linear η Kl).natDegree=16384:=Kt η Kl 14 (by decide) (by decide+kernel)
  have hdl:(linear η Cz).natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  have S4:IsCoprime pL A.e:=by
    obtain⟨u,v,eq⟩ := XA
    refine⟨u,v+u*linear η Kl, ?_⟩
    rw [raw.ej] at eq;linear_combination eq
  refine⟨R.card, ?_, ?_⟩
  · let Q := ∏ a∈R,(Polynomial.X-C a)
    have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
    have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
    refine⟨1,by decide,Q,qn,by omega, ?_⟩
    intro x hx hu
    have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
    apply(rootMultiplicity_pos qn).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
  · rw [<-nd,<-ne]
    exact L7 η A pL raw R rt hd hdl (by omega) (by omega) (by omega) (by omega)
end aSX
theorem iWm(A:CQ s p q R T)
 (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
 (J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
 (gd:A.tA B=J^(2^5))(ed:B.den=e^(2^5))
 (num:2^5*J.natDegree=524288+B.den.natDegree)
 (GA:Finset L):
 let U:=Kr (C A.eta) B.num B.den
 let y:ℤ:=U.natDegree
 let z:ℤ:=B.den.natDegree
 let j:=DE.Sw (A.tA B) U GA
 let c:=∑ x∈GA,uf0 5 J x
 y<=15744\/23296<=y\/y<=4*z+1024\/4*z+23168<=y\/24*j<=135167+3*y\/(y<=4*z+17024/\704*j<=2097152+203*y)\/(y=4*z+8192/\((y<=17920/\c<=2*z+256)\/192*j<=502400+67*y))\/(y=4*z+16384/\(j+12288<=y\/1920*j<=11788288+248*y\/(y=16384/\c<=2*z+256))):=by
 intro U y z j c
 by_cases lo:y<=15744
 ·exact .inl lo
 right
 by_cases EV:23296<=y
 ·exact .inl EV
 right
 by_cases gap:y<=4*z+1024
 ·exact .inl gap
 right
 by_cases last:4*z+23168<=y
 ·exact .inl last
 right
 have ld:(linear emb Cz).natDegree=64:=Kt emb Cz 6 unQ.1 unQ.2
 have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 (by decide) (by decide+kernel)
 obtain⟨S,a,f,ej,_,dy,_,dz,bound⟩:=bNk A B 5 J e Jn en gd ed num GA Cz Kl 16384
  (by decide) ld aHq
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change Frame S 128 16384 (linear emb Kl) (linear emb Cz) a at f
 have de:S.e=e:=by
  have dx:=A.u0d B 5 J e gd ed (linear emb Cz) (linear emb Kl) ld aHq
  change U.natDegree=max (64+4*B.den.natDegree) (128*(J+linear emb Kl*e).natDegree) at dx
  have tt:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  have eq:linear emb Kl*(S.e-e)=J+linear emb Kl*e-a:=by
   rw[<-ej,f.ej]
   linear_combination -(linear emb Kl*e)*CharTwo.two_eq_zero (R:=K[X])
  by_contra ne
  have hn:linear emb Kl≠0:=by intro n;rw[n,natDegree_zero] at hd;omega
  have le:=(natDegree_sub_le (J+linear emb Kl*e) a)
  rw[<-eq,natDegree_mul hn (sub_ne_zero.mpr ne),hd] at le
  unfold y at EV
  omega
 have nd:S.U.natDegree=y:=by unfold y;exact_mod_cast dy
 have j6:z=32*(S.e.natDegree:ℤ):=by unfold z;exact_mod_cast dz
 obtain⟨M,wm,h⟩:=aSX.iXF f (by omega) (by omega) (by omega) (by omega)
 have jm:j<=M:=bound M wm
 have L5 (h:∀i,(Ny i (S.J.map jK) (S.e.map jK)).natDegree<=2*S.e.natDegree+8):c<=2*z+256:=by
  have dh:=h 1
  rw[ej,de] at dh
  rw[de] at j6
  change (e.map jK*hasseDeriv 1 (J.map jK)+J.map jK*hasseDeriv 1 (e.map jK)).natDegree<=_ at dh
  rw[hasseDeriv_one] at dh
  have hjK:Function.Injective jK:=(algebraMap K L).injective
  have J0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
  have e0:=(Polynomial.map_ne_zero_iff hjK).mpr en
  have nz:(J.map jK*e.map jK).derivative≠0:=by
   rw[<-Polynomial.map_mul,derivative_map]
   exact(Polynomial.map_ne_zero_iff hjK).mpr df
  have J3:=cNf (J.map jK) (e.map jK) J0 e0 nz GA
  have dc:c<=32*((J.map jK*e.map jK).derivative.natDegree:ℤ):=by
   unfold c uf0
   rw[<- Finset.mul_sum]
   exact mul_le_mul_of_nonneg_left J3 (by norm_num)
  rw[derivative_mul,mul_comm (derivative (J.map jK))] at dc
  clear*-dh dc j6
  omega
 rcases h with h|⟨sg,h⟩|⟨sg,h⟩|⟨sg,h⟩
 ·left;clear*-jm nd h;omega
 ·right;left;clear*-jm nd j6 sg h;omega
 ·right;right;left;refine⟨by omega,?_⟩
  rcases h with ⟨p3,h⟩|h
  ·exact .inl ⟨by omega,L5 h⟩
  right;clear*-jm h nd;omega
 right;right;right;constructor
 ·clear*-sg j6 nd;omega
 rcases h with h|h|⟨p3,h⟩
 ·left;clear*-h jm nd;omega
 ·right;left;clear*-h jm nd;omega
 right;right;refine⟨by omega,?_⟩
 exact L5 h
theorem izs(A:CQ s p q R T)
 (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
 (r:ℕ)(J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
 (gd:A.tA B=J^(2^r))(ed:B.den=e^(2^r))
 (num:2^r*J.natDegree=524288+B.den.natDegree)
 (GA:Finset L):
 let U:=Kr (C A.eta) B.num B.den
 let y:ℚ:=U.natDegree
 let z:ℚ:=B.den.natDegree
 let j:ℚ:=DE.Sw (A.tA B) U GA
 let c:ℚ:=(∑ x∈GA,uf0 r J x:ℤ)
 min ((2^r:ℕ):ℤ) 2048=32->(y<=15744\/23296<=y\/y<=4*z+1024\/4*z+23168<=y\/24*j<=135167+3*y\/(y<=4*z+17024/\704*j<=2097152+203*y)\/(y=4*z+8192/\((y<=17920/\c<=2*z+256)\/192*j<=502400+67*y))\/(y=4*z+16384/\(j+12288<=y\/1920*j<=11788288+248*y\/(y=16384/\c<=2*z+256))))/\(y<=15744\/(23296<=y/\(24576<=y\/y<=4*z+8192\/4*z+16385<=y))\/y<=4*z+1024\/4*z+23168<=y\/24*j<=135167+3*y\/(y<=4*z+17024/\704*j<=2097152+203*y)\/(y<=4*z+16384/\c<=2*z+256)):=by
 dsimp only
 intro hr
 have eq:r=5:=by
  have hp:((2^r:ℕ):ℤ)=32:=by omega
  have h:(2:ℕ)^r=2^5:=by exact_mod_cast hp
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) h
 subst r
 have h:=iWm A B J e Jn en df gd ed num GA
 dsimp only at h
 have t:=v85full A B J e Jn en df gd ed num GA
 dsimp only at t
 exact_mod_cast And.intro h t
theorem fNN(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^j))(ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L)(d:ℤ):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let z:ℤ:=B.den.natDegree
  let H:ℤ:=((2^j:ℕ):ℤ)
  (∀k:ℤ,k=512\/k=4096\/k=7168->4*z+k<=y->
   (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
     <=8*z+(y-4*z-k))->k<=d)->min H 2048=32->
    (y=4*z+8192\/(y=4*z+16384/\24576<y))->15744<y->(y<28672\/(y=4*z+16384/\y<30720)) ->
    (704*Sw (A.tA B) U GA<=2097152+203*y\/(y=4*z+16384/\64*Sw (A.tA B) U GA<=262144+17*y))\/7168<=d:=by
 intro U y z H reb hh gap lo EV
 have hj:j=5:=by
  have hp:((2^j:ℕ):ℤ)=32:=by unfold H at hh;omega
  have h:(2:ℕ)^j=2^5:=by exact_mod_cast hp
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) h
 subst j
 have ld:(linear emb Cz).natDegree=64:=Kt emb Cz 6 unQ.1 unQ.2
 have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 (by decide) (by decide+kernel)
 obtain⟨S,a,f,ej,_,dy,_,dz,bound⟩:=bNk A B 5 J e jn en gd ed num GA Cz Kl 16384
  (by decide) ld aHq
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=32*S.e.natDegree at dz
 change Frame S 128 16384 (linear emb Kl) (linear emb Cz) a at f
 have de:S.e=e:=by
  have dx:=A.u0d B 5 J e gd ed (linear emb Cz) (linear emb Kl) ld aHq
  change U.natDegree=max (64+4*B.den.natDegree) (128*(J+linear emb Kl*e).natDegree) at dx
  have tt:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  have eq:linear emb Kl*(S.e-e)=J+linear emb Kl*e-a:=by
   rw[<-ej,f.ej]
   linear_combination -(linear emb Kl*e)*CharTwo.two_eq_zero (R:=K[X])
  by_contra ne
  have hn:linear emb Kl≠0:=by intro n;rw[n,natDegree_zero] at hd;omega
  have le:=(natDegree_sub_le (J+linear emb Kl*e) a)
  rw[<-eq,natDegree_mul hn (sub_ne_zero.mpr ne),hd] at le
  unfold y z at EV
  omega
 obtain⟨M,wm,h⟩:=aSX.aZM f (by unfold y at lo;omega) (by unfold y z at EV;omega)
  (by unfold y z at gap;omega)
 rcases h with h|h
 ·left
  have m:Sw (A.tA B) U GA<=(M:ℤ):=bound M wm
  unfold y z
  omega
 right
 apply reb 7168 (.inr (.inr rfl)) (by omega)
 intro i
 have hi:=h i
 rw[ej,de] at hi
 rw[de] at dz
 have hh0:H=32:=by unfold H;norm_num
 change 4*H*((Ny i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
 unfold z at gap ⊢
 omega
theorem ixk(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^j))(ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L)(d:ℤ):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=U.natDegree
  let z:ℤ:=B.den.natDegree
  let H:ℤ:=((2^j:ℕ):ℤ)
  (∀k:ℤ,k=512\/k=4096\/k=7168->4*z+k<=y->
   (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
     <=8*z+(y-4*z-k))->k<=d)->min H 2048=32->
    y=4*z+8192->16384<y->y<28672 ->
    64*Sw (A.tA B) U GA<=262144+17*y\/7168<=d:=by
 intro U y z H reb hh gap lo EV
 have val:=fNN A B j J e jn en gd ed num GA d reb hh (.inl gap)
 rcases val (lt_trans (by decide:(15744:ℤ)<16384) lo) (.inl EV) with h|h
 ·left
  rcases h with h|⟨hh0,_⟩
  ·change 704*Sw (A.tA B) U GA<=2097152+203*y at h;omega
  ·change y=4*z+16384 at hh0;omega
 ·exact .inr h
end
namespace fPa
local notation "Ix79" => Fin 2 ⊕ Fin 5
private def z9:Ix79->List BF64:=
 Sum.elim
  ![[iU 11785081268717619720,iU 1868731559172491661,iU 12945657096874551167,iU 4443836851160052475,iU 18406884386218116607,iU 11937177731681805862,iU 17857642265173452073],
   [iU 7726391991789584325,iU 12915358323074524421,iU 4270423832970633573,iU 2742667020244215610,iU 12746045795868817028,iU 17642852860108019898,iU 16584117925599307451]]
  ![[iU 11067305250322638403,iU 12899144279618197263,iU 14304699765334067933,iU 6078204154534359889,iU 6681173129309464367,iU 6615115973664697685,iU 7296953654860697674],
   [iU 5570974536634033266,iU 4309539031597151405,iU 5493773103800145538,iU 8847629878621747909,iU 6232163634583894698,iU 15279636662916599112,iU 2330572837303155499],
   [iU 16556137809063260946,iU 317528413007734312,iU 10664449113303526486,iU 1882227701176482964,iU 15761381471849384804,iU 5234898705843004562,iU 18179627722375557324],
   [iU 10896231154652111488,iU 14341589705490484730,iU 14870690210336888065,iU 2269345541334161513,iU 830282120954054959,iU 851073795333425587,iU 15161021418420629762],
   [iU 11868786753076578620,iU 14297406212921795145,iU 7352700727664824467,iU 11153623922912490832,iU 11007777010006749489,iU 3747360788516357696,iU 15715337938227753820]]
private def J7:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983,iU 2605943247650469149,iU 6281003321732852859,iU 92055202510182831]
private theorem y6:KT 1 4 aLX aHo (Sum.inl 0)=J7:=by decide+kernel
private def J8:List BF64:=[0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923,iU 2927571725181025902,iU 6465835359994121592,iU 3017810787958839846,iU 12666161745327777090,iU 21287126141302165]
private theorem y7:KT 1 4 aLX aHo (Sum.inl 1)=J8:=by decide+kernel
private def J9:List BF64:=[iU 2774053160146792314,iU 8031593149098091057,iU 1626954117443241611,iU 6945055332103790914,iU 9896383770254419902,iU 16930338137087454346,iU 9184863446473525817,iU 16213640378404798014,iU 18050574894283569328,1]
private theorem y8:KT 1 4 aLX aHo (Sum.inr 0)=J9:=by decide+kernel
private def S0:List BF64:=[0,iU 4434217453538490520,iU 14863800344385871798,iU 831718630394178969,iU 15588305590881227224,iU 14402229958428825785,iU 6916148002011163310,iU 13931752214822562026,iU 868989363384747198,iU 6105703808822424813,1]
private theorem y9:KT 1 4 aLX aHo (Sum.inr 1)=S0:=by decide+kernel
private def S1:List BF64:=[0,0,iU 2322049297448366215,iU 7356811269969866638,iU 495541006127658561,iU 7549703835726118081,iU 7048459002220392391,iU 17888673349677367955,iU 7210186885956321138,iU 6279147176467313812,iU 18061388202325500989,1]
private theorem z0:KT 1 4 aLX aHo (Sum.inr 2)=S1:=by decide+kernel
private def S2:List BF64:=[0,0,0,iU 3175425424908977877,iU 15607252919758498888,iU 1556635814323292854,iU 14975067897373785197,iU 14708047315811519506,iU 42203700401925416,iU 11358436996113392820,iU 17277542053276244951,iU 1584895018686421264,1]
private theorem z1:KT 1 4 aLX aHo (Sum.inr 3)=S2:=by decide+kernel
private def S3:List BF64:=[0,0,0,0,iU 3108625154537852106,iU 4073375863315135197,iU 6610380169721169096,iU 7445710693482303179,iU 7143937695300394226,iU 4990726079222186732,iU 11060270376076309754,iU 1950452029663107071,iU 840203972272512263,1]
private theorem z2:KT 1 4 aLX aHo (Sum.inr 4)=S3:=by decide+kernel
private theorem S8:∀ t:Ix79,dot 5 (z9 (Sum.inl 0)) (KT 1 4 aLX aHo t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[y6];decide+kernel
 ·erw[y7];decide+kernel
 ·erw[y8];decide+kernel
 ·erw[y9];decide+kernel
 ·erw[z0];decide+kernel
 ·erw[z1];decide+kernel
 ·erw[z2];decide+kernel
private theorem S9:∀ t:Ix79,dot 5 (z9 (Sum.inl 1)) (KT 1 4 aLX aHo t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[y6];decide+kernel
 ·erw[y7];decide+kernel
 ·erw[y8];decide+kernel
 ·erw[y9];decide+kernel
 ·erw[z0];decide+kernel
 ·erw[z1];decide+kernel
 ·erw[z2];decide+kernel
private theorem D0:∀ t:Ix79,dot 5 (z9 (Sum.inr 0)) (KT 1 4 aLX aHo t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[y6];decide+kernel
 ·erw[y7];decide+kernel
 ·erw[y8];decide+kernel
 ·erw[y9];decide+kernel
 ·erw[z0];decide+kernel
 ·erw[z1];decide+kernel
 ·erw[z2];decide+kernel
private theorem D1:∀ t:Ix79,dot 5 (z9 (Sum.inr 1)) (KT 1 4 aLX aHo t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[y6];decide+kernel
 ·erw[y7];decide+kernel
 ·erw[y8];decide+kernel
 ·erw[y9];decide+kernel
 ·erw[z0];decide+kernel
 ·erw[z1];decide+kernel
 ·erw[z2];decide+kernel
private theorem D2:∀ t:Ix79,dot 5 (z9 (Sum.inr 2)) (KT 1 4 aLX aHo t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[y6];decide+kernel
 ·erw[y7];decide+kernel
 ·erw[y8];decide+kernel
 ·erw[y9];decide+kernel
 ·erw[z0];decide+kernel
 ·erw[z1];decide+kernel
 ·erw[z2];decide+kernel
private theorem D3:∀ t:Ix79,dot 5 (z9 (Sum.inr 3)) (KT 1 4 aLX aHo t)=
  if (Sum.inr 3)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[y6];decide+kernel
 ·erw[y7];decide+kernel
 ·erw[y8];decide+kernel
 ·erw[y9];decide+kernel
 ·erw[z0];decide+kernel
 ·erw[z1];decide+kernel
 ·erw[z2];decide+kernel
private theorem D4:∀ t:Ix79,dot 5 (z9 (Sum.inr 4)) (KT 1 4 aLX aHo t)=
  if (Sum.inr 4)=t then 1 else 0:=by
 rintro(t|t)<;>fin_cases t
 ·erw[y6];decide+kernel
 ·erw[y7];decide+kernel
 ·erw[y8];decide+kernel
 ·erw[y9];decide+kernel
 ·erw[z0];decide+kernel
 ·erw[z1];decide+kernel
 ·erw[z2];decide+kernel
theorem iYg{F:Type} [Field F] [CharP F 2]{S:Source F}{p:F[X]}(η:BF64 →+* F)
  (f:Frame S 4096 512 (linear η aHo) (linear η aLX) p)
  (e0:S.e.natDegree=0)(dp:p.natDegree<=1):Pb S 128:=by
 have t:S.U.natDegree=max (4096*S.e.natDegree+2048) (4096*p.natDegree):=f.top
 have d:=f.jd
 apply u1d η aLX aHo 1 4 7 6 5 12 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) z9
 ·rintro(i|i)<;>fin_cases i<;>decide
 rintro(i|i)<;>fin_cases i
 ·exact S8
 ·exact S9
 ·exact D0
 ·exact D1
 ·exact D2
 ·exact D3
 ·exact D4
end fPa
theorem ipL(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^10))(ed:B.den=e^(2^10))
  (num:2^10*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let m:ℤ:=Sw (A.tA B) U GA
  y<=3072\/4096<y\/m<=128:=by
 intro U y m
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 10 J e jn en gd ed num GA aLX aHo 512
  (by decide) (Kt emb aLX 11 (by decide) (by decide+kernel)) fxU
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
 have t:S.U.natDegree=max (4096*S.e.natDegree+2048) (4096*a.natDegree):=f.top
 by_cases h:4096<S.U.natDegree
 ·omega
 have v:=bound _ (f.witness (fPa.iYg emb f (by omega) (by omega)))
 omega
theorem usJ(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.tA B=J^(2^j))(ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (GA:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  bGN ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Sw (A.tA B) U GA):=by
 intro U
 have cap:=aKA A B j J e jn en gd ed num GA
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fk9 _ _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cap.level1024,cap.pow,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  exact full817wide64High A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  exact full817gap48 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  exact full817lowg A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  exact full813 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=4:=y5 _ 4 hh
  subst j
  rcases dHr A B 4 J e jn en gd ed num GA (by decide) with aIp|a4M|sharp
  ·rcases fJG A B J e jn en gd ed num GA with high|low|paid
   ·exact .inl high
   ·exact False.elim ((not_lt_of_ge aIp) low)
   ·exact .inr (.inr paid)
  ·exact .inr (.inl (by unfold U;omega))
  ·exact .inr (.inr sharp)
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  exact jointv87 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  exact jointr83s192 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact jointr83s9 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact jointr83s10 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact jointr83s11 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact jointr83s13 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact jointr83s14 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact jointr83s15 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact jointv83k5 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  exact jointr81mid64 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  exact jointr81x1024x159 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  exact jointr81x1024x199 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  exact jointr81x2048x159 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact jointu81a A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact jointu81b A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  exact ilB A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact ibO A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  exact ih0 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact idt A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  exact ihY A B J e jn en gd ed num GA
 ·intro hh
  have hp:11<=j:=by
   by_contra! h
   have v:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show j<=10 by omega)
   omega
  have hv:(2048:ℕ)∣2^j:=pow_dvd_pow 2 hp
  exact_mod_cast hv
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  exact ihZ A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact isL A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact idu A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact ilC A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=8:=y5 _ 8 hh
  subst j
  exact ilD A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=9:=y5 _ 9 hh
  subst j
  exact ilE A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  exact irF A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  exact iA9 A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact isU A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=10:=y5 _ 10 hh
  subst j
  exact ipL A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  exact iAm A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  exact iAo A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact iNg A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  exact iAn A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  exact iIF A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  exact epp A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  exact epo A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=8:=y5 _ 8 hh
  subst j
  exact cti A B J e jn en gd ed num GA
 ·intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=j3 J U j jn ys GA
  have hi:2048<=(2^j:ℕ):=by exact_mod_cast large
  have c:2048*J.natDegree<=524288+B.den.natDegree:=by
   rw[<-num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=j3 J U j jn ys GA
  have hi:512<=(2^j:ℕ):=by exact_mod_cast large
  have c:512*J.natDegree<=524288+B.den.natDegree:=by
   rw[<-num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=j3 J U j jn ys GA
  have hi:256<=(2^j:ℕ):=by exact_mod_cast large
  have c:256*J.natDegree<=524288+B.den.natDegree:=by
   rw[<-num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro large
  rw[gd]
  have ys:U.Separable:=uic (c:=C A.eta) B.coprime
  have b:=j3 J U j jn ys GA
  have hi:128<=(2^j:ℕ):=by exact_mod_cast large
  have c:128*J.natDegree<=524288+B.den.natDegree:=by
   rw[<-num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num GA Cz Kl 16384
   (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=5504
  ·left;omega
  right
  by_cases tl:7424<S.U.natDegree
  ·left;omega
  right
  refine⟨by omega,?_⟩
  let c:=S.U.natDegree/128
  let M:=(16384+5*c+2*S.U.natDegree)/5
  have u:=f.hJj (by omega) (by omega) (5*c) 2 c 5 M (by unfold c;omega) rfl
    (by unfold c;omega) (by unfold c;omega) (by unfold M;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
  have pay:=bound M u
  unfold M c at pay
  omega
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num GA Cz Kl 16384
   (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=7040
  ·left;omega
  right
  have y4 (M:ℕ)(w:Witness S M):
    Sw (A.tA B) U GA<=(M:ℤ) /\
     (20*M<=11*S.U.natDegree->256*Sw (A.tA B) U GA<=36793+129*(U.natDegree:ℤ)/\(S.U.natDegree<=12288\/256*Sw (A.tA B) U GA<=33826+129*(U.natDegree:ℤ))):=by
   refine⟨bound M w,?_⟩
   intro wm
   have hh:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
   let cx:=S.U.natDegree/128
   let Bx:=(16384+57*cx+57*S.U.natDegree)/114
   have L2:=f.ujm sep hh w cx (57*cx) 57 114 Bx (by unfold cx;omega)
    (by unfold cx;omega) (by unfold Bx cx;omega) (by decide) (by decide)
    (by unfold Bx;omega) (by omega)
   have L6:=bound Bx L2
   constructor
   ·unfold Bx cx at L6;omega
   by_cases sm3:S.U.natDegree<=12288
   ·exact .inl sm3
   right
   let Cx:=(16384+62*cx+62*S.U.natDegree)/124
   have H7:=f.ujm sep hh L2 cx (62*cx) 62 124 Cx (by unfold cx;omega)
    (by unfold Bx cx;omega) (by unfold Cx cx;omega) (by decide) (by decide)
    (by unfold Cx;omega) (by omega)
   have J1:=bound Cx H7
   unfold Cx cx at J1
   omega
  by_cases sm2:S.U.natDegree<=8384
  ·right
   have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
   let M:=(16709+2*S.U.natDegree)/5
   have u0:=f.hJj (by omega) sm2 325 2 65 5 M (by decide) rfl (by decide)
     (by omega) (by unfold M;omega) (by decide) (by decide) (by unfold M;omega) (by decide)
   let B0:=(17304+67*S.U.natDegree)/127
   have u1:=f.ujm sep hd u0 65 920 67 127 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have pay:=y4 B0 u1
   unfold B0 at pay
   omega
  have sm:¬S.U.natDegree<=8384:=sm2
  by_cases HZ:32768<=S.U.natDegree
  ·left
   let y2:=S.J.natDegree
   have jd:=f.jd
   have jS:Pb S y2:=by
    refine⟨1,by decide,S.J,f.jn,by unfold y2;omega,?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw[pow_one] at nil
    rw[nil,add_zero]
    exact hJ
   have v:=bound y2 (f.witness jS)
   unfold y2 at v
   omega
  right
  have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
  by_cases ub8832:S.U.natDegree<=8832
  ·let M:=(16384+207+S.U.natDegree)/3
   have jS:=f.u1E hd 1 69 207 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   have u0:=f.witness jS
   let B0:=(16485+103*S.U.natDegree)/124
   have u1:=f.ujm sep hd u0 69 101 103 124 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(17681+67*S.U.natDegree)/128
   have u2:=f.ujm sep hd u1 69 1297 67 128 B1 (by omega)
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by decide)
   have v:=y4 _ u2
   unfold B1 at v
   omega
  by_cases ub15744:S.U.natDegree<=15744
  ·let M:=(16384+369+S.U.natDegree)/3
   have jS:=f.u1E hd 1 123 369 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   have u0:=f.witness jS
   let B0:=(16687+84*S.U.natDegree)/121
   have u1:=f.ujm sep hd u0 123 303 84 121 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(18946+67*S.U.natDegree)/128
   have u2:=f.ujm sep hd u1 123 2562 67 128 B1 (by omega)
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by decide)
   have v:=y4 _ u2
   unfold B1 at v
   omega
  by_cases ub18560:S.U.natDegree<=18560
  ·have u0:=f.witness (ukN.u8E emb f (by omega) (by omega))
   let B0:=(21316+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd u0 145 4932 65 128 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=y4 _ u1
   unfold B0 at v
   omega
  let M:=(16384+768+S.U.natDegree)/3
  have jS:=f.u1E hd 1 256 768 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness jS
  by_cases small73:S.U.natDegree<20992
  ·let B0:=(21632+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd u0 164 5248 65 128 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=y4 _ u1
   unfold B0 at v
   omega
  let B0:=(24576+65*S.U.natDegree)/128
  have u1:=f.ujm sep hd u0 256 8192 65 128 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  have v:=y4 _ u1
  unfold B0 at v
  omega
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num GA Ih FY 8192
   (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  by_cases hi:S.U.natDegree<=2304
  ·obtain⟨M,q,w⟩:=u57.l3G f sep hi
   have l:=bound M q
   omega
  omega
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num GA Ih FY 8192
   (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=2304
  ·left;omega
  right
  have y4 (M:ℕ)(w:Witness S M):
    Sw (A.tA B) U GA<=(M:ℤ) /\
     (20*M<=11*S.U.natDegree->512*Sw (A.tA B) U GA<=18237+257*(U.natDegree:ℤ)):=by
   refine⟨bound M w,?_⟩
   intro wm
   have hh:(linear emb FY).natDegree=8192:=Kt emb FY 13 unA.1 unA.2
   let cx:=S.U.natDegree/256
   let Bx:=(8192+115*cx+115*S.U.natDegree)/230
   have L2:=f.ujm sep hh w cx (115*cx) 115 230 Bx (by unfold cx;omega)
    (by unfold cx;omega) (by unfold Bx cx;omega) (by decide) (by decide)
    (by unfold Bx;omega) (by omega)
   have L6:=bound Bx L2
   unfold Bx cx at L6
   omega
  by_cases HZ:32768<=S.U.natDegree
  ·left
   let y2:=S.J.natDegree
   have jd:=f.jd
   have jS:Pb S y2:=by
    refine⟨1,by decide,S.J,f.jn,by unfold y2;omega,?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw[pow_one] at nil
    rw[nil,add_zero]
    exact hJ
   have v:=bound y2 (f.witness jS)
   unfold y2 at v
   omega
  right
  have hd:(linear emb FY).natDegree=8192:=Kt emb FY 13 unA.1 unA.2
  by_cases mid69:S.U.natDegree<=2560
  ·obtain⟨B0,u1,pay69⟩:=f.mrl hd sep (by omega) mid69
   have v:=y4 _ u1
   omega
  by_cases ub3072:S.U.natDegree<=3072
  ·have u0:=f.witness (unL.frd emb f (by omega) (by omega))
   let B0:=(9087+129*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 12 895 129 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=y4 _ u1
   unfold B0 at v
   omega
  by_cases ub9344:S.U.natDegree<=9344
  ·have u0:=f.witness (unL.cMU emb f (by omega) (by omega))
   let B0:=(9258+132*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 36 1066 132 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=y4 _ u1
   unfold B0 at v
   omega
  by_cases ub10880:S.U.natDegree<=10880
  ·have u0:=f.witness (unL.hOV emb f (by omega) (by omega))
   let B0:=(11349+129*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 42 3157 129 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=y4 _ u1
   unfold B0 at v
   omega
  let M:=(8192+384+S.U.natDegree)/3
  have jS:=f.u1E hd 1 128 384 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness jS
  let B0:=(12671+131*S.U.natDegree)/256
  have u1:=f.ujm sep hd u0 128 4479 131 256 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  have v:=y4 _ u1
  unfold B0 at v
  omega
 ·intro hh lo
  have hp:j=5:=y5 _ 5 hh
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 5 J e jn en gd ed num GA Cz Kl 16384
   (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases hi:19200<=S.U.natDegree
  ·left;omega
  right
  have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
  let M:=(16834+S.U.natDegree)/3
  have jS:=f.u1E hd 1 150 450 3 M (by omega) (.inr ⟨by decide,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have v:=bound _ (f.witness jS)
  unfold M at v
  omega
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 5 J e jn en gd ed num GA Cz Kl 16384
   (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases l12736:S.U.natDegree<=12736
  ·left
   have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(65536+S.U.natDegree+36*c)/9
   have jS:=f.u8T hd 4 c (36*c) 9 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness jS)
   unfold M c at v
   omega
  right
  by_cases l14016:S.U.natDegree<=14016
  ·left
   have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(49152+S.U.natDegree+21*c)/7
   have jS:=f.u8T hd 3 c (21*c) 7 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness jS)
   unfold M c at v
   omega
  right
  by_cases l15104:S.U.natDegree<=15104
  ·left
   have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(32768+S.U.natDegree+10*c)/5
   have jS:=f.u8T hd 2 c (10*c) 5 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness jS)
   unfold M c at v
   omega
  right
  by_cases l15744:S.U.natDegree<=15744
  ·left
   have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
   let c:=S.U.natDegree/128
   let M:=(16384+S.U.natDegree+3*c)/3
   have jS:=f.u8T hd 1 c (3*c) 3 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness jS)
   unfold M c at v
   omega
  right
  by_cases l18560:S.U.natDegree<=18560
  ·left
   have v:=bound _ (f.witness (ukN.u8E emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 6 J e jn en gd ed num GA Ih FY 8192
   (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=64*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  by_cases l3072:S.U.natDegree<=3072
  ·left
   omega
  right
  by_cases l9344:S.U.natDegree<=9344
  ·left
   have v:=bound _ (f.witness (unL.cMU emb f (by omega) (by omega)))
   omega
  right
  by_cases l10880:S.U.natDegree<=10880
  ·left
   have v:=bound _ (f.witness (unL.hOV emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
   (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases l768:S.U.natDegree<=768
  ·left
   have v:=bound _ (f.witness (unL.lKe emb f (by omega)))
   have v1:S.U.natDegree=256->Sw (A.tA B) U GA<=1:=by
    intro hy
    have vb:=bound _ (f.single (by omega) (by omega) (lXS _))
    omega
   omega
  right
  by_cases l3840:S.U.natDegree<=3840
  ·left
   have v:=bound _ (f.witness (unL.lKf emb f (by omega) (by omega)))
   omega
  right
  by_cases l6144:S.U.natDegree<=6144
  ·left
   have v:=bound _ (f.witness (unL.lKg emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=8:=y5 _ 8 hh
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 8 J e jn en gd ed num GA aeN aeK 2048
   (by decide) (Kt emb aeN 9 u4D.1 u4D.2) cxY
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  by_cases l512:S.U.natDegree<=512
  ·left
   have v:=bound _ (f.single (by omega) (by omega) (hyF _))
   omega
  right
  by_cases l1024:S.U.natDegree<=1024
  ·left
   have v:=bound _ (f.witness (utN.miv emb f (by omega) (by omega)))
   omega
  right
  by_cases l1536:S.U.natDegree<=1536
  ·left
   have v:=bound _ (f.witness (uk4.hEM emb f (by omega) (by omega)))
   omega
  right
  by_cases l2560:S.U.natDegree<=2560
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (uk4.hEM emb f ep (by omega)))
    omega
   have v:=bound _ (f.witness (utN.dHI emb f (by omega) (by omega)))
   omega
  right
  by_cases l3584:S.U.natDegree<=3584
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (uk4.fm6 emb f ep (by omega)))
    omega
   have v:=bound _ (f.witness (u1Z.jlL emb f (by omega) (by omega)))
   omega
  right
  by_cases l4608:S.U.natDegree<=4608
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (uk4.fm6 emb f ep (by omega)))
    omega
   by_cases aMR:a.coeff 3=0
   ·have v:=bound _ (f.witness (utN.jbw emb f (by omega) (by omega) aMR))
    omega
   have v:=bound _ (f.witness (u1Z.jlM emb f (by omega) (by omega) aMR))
   omega
  right
  omega
 ·intro hh
  have hp:j=9:=y5 _ 9 hh
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 9 J e jn en gd ed num GA apf aoc 1024
   (by decide) (Kt emb apf 10 u4E.1 u4E.2) cxZ
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=512*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
  by_cases l1024:S.U.natDegree<=1024
  ·left
   have v:=bound _ (f.single (by omega) (by omega) (hyG _))
   omega
  right
  by_cases l2048:S.U.natDegree<=2048
  ·left
   have v:=bound _ (f.witness (utN.dHJ emb f (by omega) (by omega)))
   omega
  right
  by_cases l3072:S.U.natDegree<=3072
  ·left
   have v:=bound _ (f.witness (uk4.fw5 emb f (by omega) (by omega)))
   omega
  right
  by_cases l4096:S.U.natDegree<=4096
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (uk4.fw5 emb f ep (by omega)))
    omega
   have jd:=f.jd
   have p3:Pb S 1024:=by
    refine⟨1,by decide,S.J,f.jn,by omega,?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw[pow_one] at nil
    rw[nil,add_zero]
    exact hJ
   have v:=bound _ (f.witness p3)
   omega
  right
  omega
 ·intro eq
  have h:j=4:=y5 _ 4 eq
  subst j
  exact⟨k25 A B J e jn en gd ed num GA,lZf A B J e jn en gd ed num GA⟩
 ·intro eq
  have h:j=4:=y5 _ 4 eq
  subst j
  exact lZh A B J e jn en gd ed num GA
 ·intro eq
  have h:j=5:=y5 _ 5 eq
  subst j
  obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num GA Cz Kl 16384
   (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases low:S.U.natDegree<=1408
  ·left;omega
  right
  by_cases high:7104<=S.U.natDegree
  ·left;omega
  right
  by_cases flat:S.U.natDegree=2048/\S.e.natDegree=0
  ·left;constructor<;>omega
  right
  obtain⟨M,mw,ml⟩:=u57.bNb f sep (by omega) (by omega) (by exact fun hy hz=>flat ⟨hy,hz⟩)
  have pay:=bound M mw
  omega
 ·intro eq
  have h:j=5:=y5 _ 5 eq
  subst j
  obtain⟨S,a,f,dy,sep,_,bound⟩:=urb A B 5 J e jn en gd ed num GA Cz Kl 16384
   (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<=2432
  ·left;omega
  right
  by_cases bg:7040<S.U.natDegree
  ·left;omega
  right
  obtain⟨M,mw,ml⟩:=f.hBm sep (by omega) (by omega)
  have pay:=bound M mw
  exact⟨by omega,by omega,by omega⟩
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num GA Ih FY 8192
   (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  have hd:(linear emb FY).natDegree=8192:=Kt emb FY 13 unA.1 unA.2
  by_cases sm:S.U.natDegree<=3072
  ·left;omega
  right
  by_cases ub9344:S.U.natDegree<=9344
  ·have u0:=f.witness (unL.cMU emb f (by omega) (by omega))
   let B0:=(9258+132*S.U.natDegree)/256
   have u1:=f.ujm sep hd u0 36 1066 132 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  right
  by_cases HZ:14336<=S.U.natDegree
  ·right;omega
  left
  let M:=(8192+384+S.U.natDegree)/3
  have jS:=f.u1E hd 1 128 384 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness jS
  let B0:=(10997+129*S.U.natDegree)/255
  have u1:=f.ujm sep hd u0 55 2805 129 255 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  let c:=S.U.natDegree/256
  let B1:=(12867+128*S.U.natDegree)/255
  have u2:=f.ujm sep hd u1 c (85*c) 128 255 B1 (by unfold c;omega)
   (by unfold B0 c;omega) (by unfold B1 c;omega) (by decide) (by decide)
   (by unfold B1 c;omega) (by omega)
  have v:=bound _ u2
  unfold B1 at v
  omega
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
   (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases p3:S.U.natDegree<=512
  ·left;omega
  right
  by_cases y768:S.U.natDegree=768
  ·left
   have val:=bound _ (f.witness (ut4.a2z emb f (by omega) 161 1 70 510 (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  right
  by_cases y1024:S.U.natDegree=1024
  ·left
   by_cases ep:0<S.e.natDegree
   ·have val:=bound _ (f.witness (ut4.a2z emb f ep 210 2 77 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   have val:=bound _ (f.witness (utT.miu emb f (by omega) (by omega)))
   omega
  right
  by_cases y1280:S.U.natDegree=1280
  ·left
   have val:=bound _ (f.witness (ut4.a2z emb f (by omega) 249 2 76 505 (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  right
  by_cases y1536:S.U.natDegree=1536
  ·left
   by_cases ep:0<S.e.natDegree
   ·have val:=bound _ (f.witness (ut4.a2z emb f ep 316 3 84 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   have val:=bound _ (f.witness (u1Z.ltm emb f (by omega) (by omega)))
   omega
  right
  by_cases y1792:S.U.natDegree=1792
  ·left
   have val:=bound _ (f.witness (ut4.a2z emb f (by omega) 350 3 84 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  right
  by_cases y2048:S.U.natDegree=2048
  ·left
   by_cases ep:0<S.e.natDegree
   ·have val:=bound _ (f.witness (ut4.a2z emb f ep 422 4 91 511 (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   by_cases aMR:a.coeff 3=0
   ·have val:=bound _ (f.witness (utN.dHH emb f (by omega) (by omega) aMR))
    omega
   have val:=bound _ (f.witness (u1Z.apL emb f (by omega) (by omega) aMR))
   omega
  right
  by_cases EV:7936<=S.U.natDegree
  ·right;omega
  left
  have val:=bound _ (f.witness (ut4.jcq emb f (by omega) (by omega)))
  split at val<;>omega
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
   (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases low:S.U.natDegree<=6144
  ·left;omega
  right
  by_cases high:8192<=S.U.natDegree
  ·left;omega
  right
  have H0:6400<=S.U.natDegree:=by omega
  have H1:S.U.natDegree<=7936:=by omega
  refine⟨by omega,?_⟩
  by_cases ep:0<S.e.natDegree
  ·have val:=bound _ (f.witness (ut4.a2z emb f ep ((S.U.natDegree-2000)/2) 15 169 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  have ge:S.e.natDegree=0:=by omega
  by_cases h:S.U.natDegree=6656
  ·have val:=bound _ (f.witness (f.eiG ge h))
   omega
  by_cases h:S.U.natDegree=7168
  ·have val:=bound _ (f.witness (f.eiH ge h))
   omega
  have val:=bound _ (f.witness (f.eiI ge (by omega)))
  omega
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
   (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  refine⟨?_,?_,?_⟩
  ·intro eq512
   have v:=bound _ (f.witness (uzx.mit emb f (by omega) (by omega)))
   omega
  ·by_cases lo:S.U.natDegree<=768
   ·left;omega
   right
   by_cases hi:4096<=S.U.natDegree
   ·left;omega
   right
   by_cases ep:0<S.e.natDegree
   ·left
    have v:=bound _ (f.witness (uk4.cMZ emb f ep (by omega)))
    omega
   have e0:S.e.natDegree=0:=by omega
   by_cases q:S.U.natDegree<=1024
   ·left
    have v:=bound _ (f.witness (utN.cxK emb f e0 (by omega)))
    omega
   right
   refine⟨by omega,?_⟩
   by_cases q3:S.U.natDegree=1536
   ·left
    have v:=bound _ (f.witness (f.lWE e0 q3))
    omega
   right
   by_cases q4:S.U.natDegree=2048
   ·left
    by_cases aMR:a.coeff 3=0
    ·have v:=bound _ (f.witness (utN.dHH emb f e0 (by omega) aMR))
     omega
    have v:=bound _ (f.witness (u1Z.apL emb f e0 (by omega) aMR))
    omega
   right
   by_cases q5:S.U.natDegree=2560
   ·left
    have v:=bound _ (f.witness (f.hNG e0 q5))
    omega
   right
   by_cases q6:S.U.natDegree=3072
   ·left
    have v:=bound _ (f.witness (f.lVI e0 q6))
    omega
   right
   have v:=bound _ (f.witness (f.fxE e0 (by omega)))
   omega
  ·by_cases lo:S.U.natDegree<=3840
   ·left;omega
   right
   by_cases hi:S.U.natDegree<=8192
   ·left
    have v:=bound _ (f.witness (ut4.aLH emb f (by omega) hi))
    omega
   by_cases eq73:S.U.natDegree=8448
   ·left
    have K2:0<S.e.natDegree:=by omega
    have v:=bound _ (f.witness (ut4.a2z emb f K2 2960 16 176 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
    omega
   right;omega
 ·intro hh lim73
  have hp:j=8:=y5 _ 8 hh
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 8 J e jn en gd ed num GA aeN aeK 2048
   (by decide) (Kt emb aeN 9 u4D.1 u4D.2) cxY
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  by_cases ep:0<S.e.natDegree
  ·right
   have v:=bound _ (f.witness (uk4.fm6 emb f ep (by omega)))
   omega
  left;omega
 ·intro large
  by_cases hi:12<=j
  ·left
   have EV:(2:ℕ)^12<=2^j:=Nat.pow_le_pow_right (by decide) hi
   omega
  right
  have hp:j=11:=by
   by_contra b
   have p3:(2:ℕ)^j<=2^10:=Nat.pow_le_pow_right (by decide) (by omega)
   omega
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 11 J e jn en gd ed num GA cAo bHP 256
   (by decide) (Kt emb cAo 12 (by decide) (by decide+kernel)) mG2
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have top:S.U.natDegree=max (8192*S.e.natDegree+4096) (8192*a.natDegree):=f.top
  by_cases sm:S.U.natDegree<8192
  ·left
   have v:=bound _ (f.single (by omega) (by omega) (lXR _))
   omega
  right;omega
 ·intro eq
  have hp:j=5:=y5 _ 5 eq
  subst j
  obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 5 J e jn en gd ed num GA Cz Kl 16384
   (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have top:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases lo:S.U.natDegree<=20928
  ·left;omega
  right
  by_cases hi:32768<=S.U.natDegree
  ·left;omega
  right
  have bot:20992<=S.U.natDegree:=by omega
  let c:=S.U.natDegree/128
  have dc:max S.e.natDegree a.natDegree<=c:=by unfold c;omega
  have cc:128*c<=S.U.natDegree/\S.U.natDegree<128*c+128:=by unfold c;omega
  constructor
  ·have hd:(linear emb Kl).natDegree=16384:=Kt emb Kl 14 uhw.1 uhw.2
   let M:=(16384+768+S.U.natDegree)/3
   have jS:=f.u1E hd 1 256 768 3 M (by omega) (.inr ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   let B0:=(24576+65*S.U.natDegree)/128
   have u1:=f.ujm sep hd (f.witness jS) 256 8192 65 128 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(16384+59*c+29*S.U.natDegree)/59
   have u2:=f.ujm sep hd u1 c (59*c) 29 59 B1 dc
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by omega)
   have h:=bound _ u2
   unfold B1 at h;omega
  by_cases h:25088<=S.U.natDegree
  ·left;omega
  right
  have u:=f.witness (ei6.lKT emb f bot (by omega))
  have pay:=bound _ u
  omega
 ·intro eq
  have h:j=4:=y5 _ 4 eq
  subst j
  refine⟨uA2f A B J e jn en gd ed num GA,?_,iIs A B J e jn en gd ed num GA⟩
  rcases dHr A B 4 J e jn en gd ed num GA (by decide) with EV|a4M|sharp
  ·exact .inl EV
  ·exact .inr (.inl (le_of_lt a4M))
  ·exact .inr (.inr sharp)
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num GA Ih FY 8192
   (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  constructor
  ·obtain⟨M,w,_,a1,a2⟩:=Frame.hTV f
   have val:=bound _ w
   constructor
   ·clear a2;omega
   ·clear a1;omega
  ·constructor
   ·obtain⟨M,w,h75⟩:=Frame.itk f
    have val:=bound _ w
    clear*-val dy dz h75
    omega
   ·obtain⟨M,w,h75⟩:=Frame.iAa f
    have val:=bound _ w
    clear*-val dy dz h75
    omega
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 6 J e jn en gd ed num GA Ih FY 8192
   (by decide) (Kt emb Ih 7 ujt.1 ujt.2) aLI
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  obtain⟨M,w,t,_⟩:=Frame.hTV f
  have val:=bound _ w
  omega
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
   (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have top:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases low:S.U.natDegree<=6144
  ·left;omega
  right
  by_cases high:8448<=S.U.natDegree
  ·right;omega
  left
  have X0:S.U.natDegree<=8192:=by omega
  by_cases ep:0<S.e.natDegree
  ·have v:=bound _ (f.witness (ut4.a2z emb f ep ((28735+176*S.U.natDegree)/512) 16 176 512
     (by omega) (by decide) (by decide) (by omega) (by decide)))
   omega
  have ge:S.e.natDegree=0:=by omega
  by_cases t:S.U.natDegree=6656
  ·have v:=bound _ (f.witness (f.eiG ge t))
   omega
  by_cases t:S.U.natDegree=7168
  ·have v:=bound _ (f.witness (f.eiH ge t))
   omega
  by_cases t:S.U.natDegree=7680
  ·have v:=bound _ (f.witness (f.eiI ge t))
   omega
  have v:=bound _ (f.witness (ut4.hIb emb f ge (by omega)))
  omega
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e jn en gd ed num GA Qm Os 4096
   (by decide) (Kt emb Qm 8 uqC.1 uqC.2) aRl
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U GA<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  have q:=uxY.pass emb f (B.den.natDegree:ℤ) (U.natDegree:ℤ) (Sw (A.tA B) U GA)
    ((U.natDegree:ℤ)-4*(B.den.natDegree:ℤ)) (by omega) (by omega) (by omega)
    (by intro dv;omega) (fun i ci=>bound i (f.witness ci)) (by intros;omega)
  unfold uxY.Shape at q
  omega
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  exact izJ A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  exact izI A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  exact ilz A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  exact ilx A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=9:=y5 _ 9 hh
  subst j
  exact isK A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=7:=y5 _ 7 hh
  subst j
  exact isJ A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=6:=y5 _ 6 hh
  subst j
  exact ilA A B J e jn en gd ed num GA
 ·intro hh
  have hp:j=5:=y5 _ 5 hh
  subst j
  exact ily A B J e jn en gd ed num GA
end
end ProximityPrize.SubmissionBinaryLower.DE
end UnitJClose53
