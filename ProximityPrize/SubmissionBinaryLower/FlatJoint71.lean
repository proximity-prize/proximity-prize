import ProximityPrize.SubmissionBinaryLower.MassCancelG69
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace ece
variable {F:Type} [Field F] [CharP F 2]{S:Source F}
variable {a b c P D:ℕ}{p q h l:F[X]}
private lemma wh(k:GQ S a b c p)(e:S.e.natDegree=0)(d:S.e≠0):
  GQ S 0 0 c p:=by
 obtain⟨z,hz⟩:=natDegree_eq_zero.mp e
 have l:z≠0:=by intro h;apply d;rw[<-hz,h,map_zero]
 obtain⟨W,dw,hw⟩:=k
 refine⟨C (C ((z^a)⁻¹*z^b))*W,(natDegree_C_mul_le _ _).trans dw,?_⟩
 intro R _ _ σ x y nil f g j
 have v:=hw R σ x y nil f g j
 rw[<-hz,eval₂_C] at v
 rw[pow_zero,one_mul,one_mul,map_mul,bY4,map_mul,map_pow,mul_assoc,<-v,
  <-map_pow,<-mul_assoc,<-map_mul,inv_mul_cancel₀ (pow_ne_zero _ l),map_one,one_mul]
private lemma wi(b:GQ S 0 0 c p){n:ℕ}(a:p.natDegree=n)(e:0<n):
  abG S 0 0 c 0 n:=by
 have d:p≠0:=by intro z;rw[z,natDegree_zero] at a;omega
 exact⟨⟨1,one_ne_zero,natDegree_one,by simpa using (GQ.const S 1).raise (Nat.zero_le c)⟩,
     ⟨p,d,by omega,b⟩⟩
private lemma wc{n:ℕ}(a:q.coeff n≠0)(p:F[X]):
  ∃ z:F,(p+C z*q).coeff n=0:=by
 exact⟨-p.coeff n/q.coeff n,by rw[coeff_add,coeff_C_mul,div_mul_cancel₀ _ a,add_neg_cancel]⟩
private lemma wa{n:ℕ}(b:p.natDegree=n)(a:0<n):p.coeff n≠0:=by
 subst n
 apply leadingCoeff_ne_zero.mpr
 intro z
 rw[z,natDegree_zero] at a
 omega
private lemma wn(f:Frame S P D h l p)(e:S.e.natDegree=0)
  (sp:aa5 h){j:ℕ}(b:p.natDegree<j)(a:S.J.coeff j≠0):∃ k,j=2^k:=by
 obtain⟨z,hz⟩:=natDegree_eq_zero.mp e
 rw[f.ej,<-hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt b,add_zero] at a
 exact sp j oT (left_ne_zero_of_mul a)
private lemma wp(f:Frame S P D h l p)(e:S.e.natDegree=0)
  {i:ℕ}(a:P=2^i){j:ℕ}(d:l.natDegree<j)(b:S.U.coeff j≠0):P∣j:=by
 have c:(l*S.e^S.ℓ).natDegree<j:=natDegree_mul_le.trans_lt (by rw[natDegree_pow,e];omega)
 rw[f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt c,zero_add,f.len,a] at b
 obtain⟨k,hk,_⟩:=uiL _ _ _ b
 exact⟨k,by rw[a,hk,Nat.mul_comm]⟩
private lemma wg{n:ℕ}(u:p.natDegree<=n)(v:q.natDegree<=n)(z:F):
 (p+C z*q).natDegree<=n:=natDegree_add_le _ _ |>.trans (max_le u ((natDegree_C_mul_le _ _).trans v))
private lemma wb{n:ℕ}(u:p.natDegree<=n)(v:q.natDegree<=n)(a:0<n)
 {z:F}(b:(p+C z*q).coeff n=0):(p+C z*q).natDegree<n:=by
 have h:=wg u v z
 exact lt_of_le_of_ne h (fun e=>wa e a b)
private def T(d:ℕ)(p:F[X]):= ∀ j,d<j->p.coeff j≠0->128∣j
private lemma T.mix{d:ℕ}(x:T d p)(y:T d q)(z:F):T d (p+C z*q):=by
 intro j b c
 by_cases a:p.coeff j=0
 ·rw[coeff_add,coeff_C_mul,a,zero_add] at c
  exact y _ b (right_ne_zero_of_mul c)
 exact x _ b a
private lemma T.force{d:ℕ}(x:T d p)(a:d<p.natDegree):128∣p.natDegree:=
 x _ a (wa rfl oT)
private lemma T.prod{a b c d t:ℕ}(u:T a p)(v:T b q)
 (du:p.natDegree<=c)(s:q.natDegree<=d)(x:a+d<=t)(y:b+c<=t):T t (p*q):=by
 intro j z l
 by_contra g
 apply l
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 rintro⟨i,k⟩ hk
 have w:i+k=j:=Finset.mem_antidiagonal.mp hk
 by_cases e:p.coeff i=0
 ·simp[e]
 by_cases f:q.coeff k=0
 ·simp[f]
 have n:i<=p.natDegree:=le_of_not_gt fun h=>e (coeff_eq_zero_of_natDegree_lt h)
 have r:k<=q.natDegree:=le_of_not_gt fun h=>f (coeff_eq_zero_of_natDegree_lt h)
 have m:=u i oT e
 have o:=v k oT f
 omega
private lemma wm{a c d b:ℕ}(u:T a p)(v:T b q)
 (m:p.natDegree=c)(x:q.natDegree<=d)(f:q.coeff b≠0)
 (s:¬128∣b)(bound:a+d<c+b):(p*q).coeff (c+b)≠0:=by
 have w:=u c (by have:b<=q.natDegree:=le_of_not_gt fun h=>f (coeff_eq_zero_of_natDegree_lt h);omega)
   (wa m (by have:b<=q.natDegree:=le_of_not_gt fun h=>f (coeff_eq_zero_of_natDegree_lt h);omega))
 rw[coeff_mul,Finset.sum_eq_single (c,b)]
 ·exact mul_ne_zero (wa m (by have:b<=q.natDegree:=le_of_not_gt fun h=>f (coeff_eq_zero_of_natDegree_lt h);omega)) f
 ·rintro⟨i,k⟩ hk ne
  have z:i+k=c+b:=Finset.mem_antidiagonal.mp hk
  by_cases g:p.coeff i=0
  ·simp[g]
  by_cases j:q.coeff k=0
  ·simp[j]
  have o:i<=p.natDegree:=le_of_not_gt fun h=>g (coeff_eq_zero_of_natDegree_lt h)
  have t:k<=q.natDegree:=le_of_not_gt fun h=>j (coeff_eq_zero_of_natDegree_lt h)
  have y:i≠c:=fun e=>ne (Prod.ext e (show k=b by omega))
  have n:=u i oT g
  have r:=v k oT j
  omega
 ·intro l
  exact(l (Finset.mem_antidiagonal.mpr rfl)).elim
private lemma we{q:F[X]}(f:GQ S 0 0 16 q)(g:abG S 0 0 0 0 2048)
 (d:S.ℓ=128)(h:q.natDegree<=16384)(e:32∣q.natDegree)(c:¬2048∣q.natDegree):
 Pb S 1800:=by
 apply FU (wi f rfl oT) g (flat S) 1 96 0 31 128 _ oQ oT
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have a:i.val=0\/i.val=1:=by omega
  have b:i'.val=0\/i'.val=1:=by omega
  rcases a with a|a<;>rcases b with b|b<;>rw[a,b] at eq<;>
    simp only[zero_mul,one_mul,mul_zero] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private def V(S:Source F)(R:F[X]):Prop:=
 GQ S 0 0 16 R/\T 64 R/\a5o S 1 R /\ ∃ c:F,R.derivative=S.J.derivative+C c
private structure Basis (S:Source F):Prop where
 du:S.U.natDegree=2048
 len:S.ℓ=128
 pk:GQ S 0 0 0 S.U
 lat:∀k:ℕ,T 64 (S.U^(2^k))
 dc:∃ c:F,S.U.derivative=C c
 u64:S.U.coeff 64≠0
 short:∀ k i:ℕ,32< i->i<64->(S.U^(2^k)).coeff i=0
 det:(S.U^2).coeff 32*S.U.coeff 64≠(S.U^2).coeff 64*S.U.coeff 32
private lemma wl(η:BF64 →+* F)
 (f:Frame S 128 16384 (linear η Kl) (linear η Cz) p)
 (e:S.e.natDegree=0)(y:S.U.natDegree=2048):V S S.J/\Basis S:=by
 have t:=f.top
 have G:S.e.natDegree+max S.e.natDegree p.natDegree<=16:=by omega
 obtain⟨pj,_,pu,_⟩:=f.pack G
 let u:=S.e.coeff 0
 have eu:S.e=C u:=eq_C_of_natDegree_eq_zero e
 have w:u≠0:=by intro z;exact f.en (by rw[eu,z,map_zero])
 have b (k:ℕ):S.U^(2^k)=C ((u^128)^(2^k))*linear η (shift k Cz)+(p^(2^k))^(2^7):=by
  rw[<-ujc,f.eu,f.len,eu,<-map_pow (C:F →+* F[X]) u 128,mul_comm (linear η Cz),
    add_pow_char_pow _ _ 2,mul_pow,<-map_pow (C:F →+* F[X]) (u^128),<-pow_mul p 128,<-pow_mul p (2^k),Nat.mul_comm 128]
  try rfl
 have g (k j:ℕ)(js:j<7):(S.U^(2^k)).coeff (2^j)=
     (u^128)^(2^k)*η (Gg (shift k Cz) j):=by
  rw[b k,coeff_add,coeff_C_mul,uek,a5k _ 7 _ (by interval_cases j<;>decide),add_zero]
 have l (r i:ℕ)(hr:64< i)(c:i=2^r):128∣i:=by
  have o:7<=r:=by by_contra! v;interval_cases r<;>norm_num at c<;>omega
  rw[c]
  exact pow_dvd_pow 2 o
 refine⟨⟨wh pj e f.en,?_,?_,0,by simp⟩,⟨y,f.len,wh pu e f.en,?_,?_,?_,?_,?_⟩⟩
 ·intro i m n
  obtain⟨r,c⟩:=wn f e (ueW η Kl) oT n
  exact l r i m c
 ·intro R _ _ σ x y nil H _ _
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact H
 ·intro k i m n
  by_contra d
  rw[b k,coeff_add,coeff_C_mul,a5k _ 7 i d,add_zero] at n
  obtain⟨r,c⟩:=usv η (shift k Cz) i (right_ne_zero_of_mul n)
  exact d (l r i m c)
 ·refine⟨u^128*η (Gg Cz 0),?_⟩
  have q (xs:List BF64):derivative (linear η xs)=C (η (Gg xs 0)):=by
   cases xs with
   | nil=>simp[linear,Fq.leval,Gg]
   | cons a as=>
    rw[cK8,derivative_add,derivative_C_mul,derivative_X,derivative_expand]
    rw[CharP.cast_eq_zero (R:=F[X]) 2];simp[Gg]
  rw[f.eu,f.len,eu,<-map_pow (C:F →+* F[X]) u 128,mul_comm (linear η Cz),derivative_add,derivative_C_mul,q,derivative_pow,map_mul]
  have z:(128:F)=0:=by
   rw[show (128:F)=2*64 by norm_num,CharTwo.two_eq_zero,zero_mul]
  norm_num;exact Or.inl (Or.inl z)
 ·have h:=g 0 6 oQ
  rw[pow_zero,pow_one,pow_one] at h
  change S.U.coeff 64=u^128*η (Gg Cz 6) at h
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ w) ((map_ne_zero η).mpr unQ.2)
 ·intro k i K m
  rw[b k,coeff_add,coeff_C_mul,a5k _ 7 i (by norm_num;omega),add_zero]
  have a:(linear η (shift k Cz)).coeff i=0:=by
   by_contra I
   obtain⟨r,c⟩:=usv η _ i I
   by_cases s:r<6
   ·interval_cases r<;>norm_num at c<;>omega
   have:=Nat.pow_le_pow_right (by decide:0<2) (show 6<=r by omega)
   omega
  rw[a,mul_zero]
 ·have A:=g 0 5 oQ
  have B:=g 0 6 oQ
  have D:=g 1 5 oQ
  have E:=g 1 6 oQ
  simp only[pow_zero,pow_one] at A B D E
  change (S.U^2).coeff (2^5)*S.U.coeff (2^6)≠(S.U^2).coeff (2^6)*S.U.coeff (2^5)
  rw[A,B,D,E,mul_mul_mul_comm ((u^128)^2),mul_mul_mul_comm ((u^128)^2) (η (Gg (shift 1 Cz) 6)),
    <-map_mul,<-map_mul]
  apply mt (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 128 w)) (pow_ne_zero 128 w)))
  exact fun c=>(show Gg (shift 1 Cz) 5*Gg (shift 0 Cz) 6 ≠
    Gg (shift 1 Cz) 6*Gg (shift 0 Cz) 5 by decide+kernel) (η.injective c)
private lemma Basis.ux(b:Basis S):abG S 0 0 0 0 2048:=wi b.pk b.du oQ
private lemma Basis.pp(b:Basis S)(n:ℕ):GQ S 0 0 0 (S.U^n):=by
 simpa using b.pk.pow n
private lemma V.drop(g:V S p)(b:Basis S)(k:ℕ)(z:F):
 V S (p+C z*S.U^(2^k)):=by
 obtain⟨pk,lat,ev,u,du⟩:=g
 refine⟨pk.add (((b.pp _).scale z).raise oQ),lat.mix (b.lat k) z,?_,?_⟩
 ·intro R _ _ σ x y nil c a d
  rw[map_add,ev R σ x y nil c a d,map_mul,map_pow]
  rw[pow_one] at nil
  have e:eval₂RingHom σ x S.U=0:=a
  rw[nil,add_zero,e,zero_pow (by positivity),mul_zero,add_zero]
 ·rw[derivative_add,derivative_C_mul,du]
  cases k with
  | zero=>
   obtain⟨v,dv⟩:=b.dc
   exact⟨u+z*v,by rw[pow_zero,pow_one,dv,map_add,map_mul,add_assoc]⟩
  | succ k=>
   refine⟨u,?_⟩
   rw[pow_succ,pow_mul,derivative_pow,CharP.cast_eq_zero (R:=F) 2]
   simp
private lemma wk(b:Basis S)(f:¬Pb S 1800)(d:S.J.derivative.natDegree≠0)
 (g:V S p)(j:p.natDegree<=16384):2048∣p.natDegree/\0<p.natDegree:=by
 by_cases e:p.natDegree<=1800
 ·exfalso
  by_cases zero:p=0
  ·obtain⟨c,hc⟩:=g.2.2.2
   rw[zero,derivative_zero] at hc
   have h:S.J.derivative=C (-c):=by rw[map_neg];exact eq_neg_of_add_eq_zero_left hc.symm
   exact d (by rw[h,natDegree_C])
  exact f ⟨1,by decide,p,zero,by omega,g.2.2.1⟩
 have a:=g.2.1.force oT
 exact⟨by by_contra k;exact f (we g.1 b.ux b.len j oT k),by omega⟩
private lemma wo(b:Basis S)(g:V S p)(k:ℕ)(d:p.natDegree=2^k*2048):
 ∃ R:F[X],V S R/\R.natDegree<p.natDegree:=by
 have a:0<p.natDegree:=by rw[d];positivity
 have c:(S.U^(2^k)).natDegree=p.natDegree:=by rw[natDegree_pow,b.du,d]
 obtain⟨z,hz⟩:=wc (wa c a) p
 exact⟨_,g.drop b k z,wb le_rfl c.le a hz⟩
private lemma wd{Q R:F[X]}(b:Basis S)(g:V S p)
 (E:GQ S 0 0 0 Q)(G:GQ S 0 0 0 R)
 {a c d j:ℕ}(k:T a Q)(s:T j R)
 (o:Q.natDegree=c)(q:R.natDegree<=d)(n:R.coeff j≠0)
 (A:¬128∣j)(J:32∣j)(m:a+d<c+j)(h:64<c+j)
 (z:F)(H:z≠0)
 (y:(p+C z*(Q*R)).natDegree<=16384)
 (f:∀i:ℕ,c+j<=i->i<=(p+C z*(Q*R)).natDegree->¬2048∣i):Pb S 1800:=by
 have x:=k.prod s o.le q (t:=c+j) oT oT
 have r:c+j<=(p+C z*(Q*R)).natDegree:=by
  have u:=wm k s o q n A m
  have v:=k.force (show a<Q.natDegree by have:j<=R.natDegree:=le_natDegree_of_ne_zero n;omega)
  have w:p.coeff (c+j)=0:=by by_contra D;have:=g.2.1 _ h D;omega
  apply le_natDegree_of_ne_zero
  rw[coeff_add,coeff_C_mul,w,zero_add]
  exact mul_ne_zero H u
 have e:GQ S 0 0 0 (Q*R):=by simpa using E.mul G
 apply we (g.1.add ((e.scale z).raise oQ)) b.ux b.len y _ (f _ r le_rfl)
 rcases r.eq_or_lt with I|B
 ·have u:=k.force (show a<Q.natDegree by have:j<=R.natDegree:=le_natDegree_of_ne_zero n;omega)
  omega
 have l:T (c+j) p:=fun i t=>g.2.1 i oT
 have:=(l.mix x z).force B
 omega
private lemma wf(b:Basis S)(g:V S p)(k a:ℕ)(q:2<=k)(n:k<=6)
 (j:T a (S.U^k))(f:a+2048<k*2048+64)
 (deg:p.natDegree=(k+1)*2048):Pb S 1800:=by
 have h:(S.U^k*S.U).natDegree=p.natDegree:=by rw[<-pow_succ,natDegree_pow,b.du,deg]
 have d:0<p.natDegree:=by omega
 obtain⟨z,hz⟩:=wc (wa h d) p
 have m:z≠0:=by
  intro e
  rw[e,map_zero,zero_mul,add_zero] at hz
  exact wa rfl d hz
 have o:=wb (le_refl _) h.le d hz
 have l:T 64 S.U:=by simpa using b.lat 0
 refine wd b g (b.pp k) b.pk j l (c:=k*2048) (by rw[natDegree_pow,b.du]) b.du.le b.u64
   oQ oQ f oT z m oT ?_
 intro i r s
 omega
private lemma wj(b:Basis S)(g:V S p)(deg:p.natDegree=12288):Pb S 1800:=by
 have u:T 64 (S.U^4):=b.lat 2
 have H:T 64 (S.U^2):=b.lat 1
 have M:T 64 S.U:=by simpa using b.lat 0
 have k:(S.U^4).natDegree=8192:=by rw[natDegree_pow,b.du]
 have A:(S.U^2).natDegree=4096:=by rw[natDegree_pow,b.du]
 have D:(S.U^6).natDegree=12288:=by rw[natDegree_pow,b.du]
 have B:(S.U^5).natDegree=10240:=by rw[natDegree_pow,b.du]
 obtain⟨z,hz⟩:=wc (wa D oQ) p
 have x:z≠0:=by intro e;rw[e,map_zero,zero_mul,add_zero] at hz;exact wa deg oQ hz
 let w:=p+C z*S.U^6
 have P:w.natDegree<12288:=wb deg.le D.le oQ hz
 by_cases d:10240<w.natDegree
 ·have L:T 8256 p:=fun i t=>g.2.1 i oT
  have t:T 8256 (S.U^6):=by
   rw[show (6:ℕ)=4+2 by decide,pow_add]
   exact u.prod H k.le A.le oQ oQ
  have m:=(L.mix t z).force (show 8256<w.natDegree by omega)
  change 128∣w.natDegree at m
  exact we (q:=w) (g.1.add (((b.pp _).scale z).raise oQ)) b.ux b.len
    oT oT oT
 obtain⟨v,hv⟩:=wc (wa B oQ) w
 have o:(w+C v*S.U^5).natDegree<10240:=wb (le_of_not_gt d) B.le oQ hv
 let r:=v/z
 let R:=S.U^2+C r*S.U
 have J:p+C z*(S.U^4*R)=w+C v*S.U^5:=by
  have O:z*r=v:=mul_div_cancel₀ v x
  unfold R w
  rw[<-O,map_mul];ring
 rw[<-J] at o
 have E:R.natDegree<=4096:=wg A.le (b.du.le.trans oQ) r
 have y:GQ S 0 0 0 R:=(b.pp 2).add (b.pk.scale r)
 have f:T 64 R:=H.mix M r
 by_cases G:R.coeff 64≠0
 ·refine wd b g (b.pp 4) y u f k E G oQ oQ oQ
    oQ z x oT ?_
  intro i h N
  omega
 have c:R.coeff 64=0:=not_not.mp G
 have a:R.coeff 32≠0:=by
  intro a
  unfold R at c a
  rw[coeff_add,coeff_C_mul] at c a
  apply b.det
  linear_combination S.U.coeff 64*a-S.U.coeff 32*c
 have n:T 32 R:=by
  intro i h s
  by_cases j:64< i
  ·exact f _ j s
  have t:i<64:=by
   by_contra I
   have K:i=64:=by omega
   exact s (K.symm ▸ c)
  have l:S.U.coeff i=0:=by simpa using b.short 0 i h t
  have m:(S.U^2).coeff i=0:=b.short 1 i h t
  exact(s (by unfold R;rw[coeff_add,coeff_C_mul,m,l,mul_zero,add_zero])).elim
 refine wd b g (b.pp 4) y u n k E a oQ oQ oQ
    oQ z x oT ?_
 intro i h N
 omega
lemma eeO(η:BF64 →+* F)
 (f:Frame S 128 16384 (linear η Kl) (linear η Cz) p)
 (e:S.e.natDegree=0)(y:S.U.natDegree=2048):Pb S 1800\/S.J.derivative.natDegree=0:=by
 classical
 by_contra! t
 obtain⟨no,nz⟩:=t
 obtain⟨g,b⟩:=wl η f e y
 let o (d:ℕ):Prop:=∃ R,V S R/\R.natDegree=d
 have s:∃ d,o d:=⟨_,_,g,rfl⟩
 have le:Nat.find s<=16384:=Nat.find_min' s (show o 16384 from ⟨S.J,g,by rw[f.jd,e]⟩)
 obtain⟨R,r,dr⟩:=Nat.find_spec s
 have C:R.natDegree<=16384:=dr.le.trans le
 have n (k:ℕ)(j:R.natDegree=2^k*2048):False:=by
  obtain⟨q,gq,hq⟩:=wo b r k j
  exact Nat.find_min s (hq.trans_eq dr) (show o q.natDegree from ⟨q,gq,rfl⟩)
 obtain⟨m,h⟩:=wk b no nz r C
 have u:R.natDegree≠6144:=fun a=>no (wf b r 2 64 oQ oQ (b.lat 1) oQ a)
 have v:R.natDegree≠10240:=fun a=>no (wf b r 4 64 oQ oQ (b.lat 2) oQ a)
 have D:R.natDegree≠12288:=fun a=>no (wj b r a)
 have l:T 8256 (S.U^6):=by
  rw[show (6:ℕ)=4+2 by decide,pow_add]
  exact(b.lat 2).prod (b.lat 1) (c:=8192) (d:=4096)
   (by rw[natDegree_pow,y]<;>decide) (by rw[natDegree_pow,y]<;>decide) oQ oQ
 have w:R.natDegree≠14336:=fun a=>no (wf b r 6 8256 oQ oQ l oQ a)
 have x:=n 0
 have z:=n 1
 have A:=n 2
 have B:=n 3
 norm_num at x z A B
 omega
