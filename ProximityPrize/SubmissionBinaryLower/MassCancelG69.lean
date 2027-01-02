import ProximityPrize.SubmissionBinaryLower.GridPlusG69
import ProximityPrize.SubmissionBinaryLower.MassSeedG69
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 3300000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace ut4
variable {F:Type} [Field F] [CharP F 2]{S:Source F}
variable {a b c P D:ℕ}{p q h l:F[X]}
private lemma wb(k:GQ S a b c p)(e:S.e.natDegree=0)(d:S.e≠0):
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
private lemma Q(b:GQ S 0 0 c p){n:ℕ}(a:p.natDegree=n)(e:0<n):
  abG S 0 0 c 0 n:=by
 have d:p≠0:=by intro z;rw[z,natDegree_zero] at a;omega
 exact⟨⟨1,one_ne_zero,natDegree_one,by simpa using (GQ.const S 1).raise (Nat.zero_le c)⟩,
     ⟨p,d,by omega,b⟩⟩
private lemma wa{n:ℕ}(a:q.coeff n≠0)(p:F[X]):
  ∃ z:F,(p+C z*q).coeff n=0:=by
 exact⟨-p.coeff n/q.coeff n,by rw[coeff_add,coeff_C_mul,div_mul_cancel₀ _ a,add_neg_cancel]⟩
private lemma N{n:ℕ}(b:p.natDegree=n)(a:0<n):p.coeff n≠0:=by
 subst n
 apply leadingCoeff_ne_zero.mpr
 intro z
 rw[z,natDegree_zero] at a
 omega
private lemma wp(f:Frame S P D h l p)(e:S.e.natDegree=0)
  (sp:aa5 h){j:ℕ}(b:p.natDegree<j)(a:S.J.coeff j≠0):∃ k,j=2^k:=by
 obtain⟨z,hz⟩:=natDegree_eq_zero.mp e
 rw[f.ej,<-hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt b,add_zero] at a
 exact sp j oT (left_ne_zero_of_mul a)
private lemma wr(f:Frame S P D h l p)(e:S.e.natDegree=0)
  {i:ℕ}(a:P=2^i){j:ℕ}(d:l.natDegree<j)(b:S.U.coeff j≠0):P∣j:=by
 have c:(l*S.e^S.ℓ).natDegree<j:=natDegree_mul_le.trans_lt (by rw[natDegree_pow,e];omega)
 rw[f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt c,zero_add,f.len,a] at b
 obtain⟨k,hk,_⟩:=uiL _ _ _ b
 exact⟨k,by rw[a,hk,Nat.mul_comm]⟩
private lemma wn(t:ℕ)(b:5<=t)(a:t<9):32<=2^t/\2^t<512:=
 ⟨Nat.pow_le_pow_right (by decide:0<2) b,Nat.pow_lt_pow_right (by decide:1<2) a⟩
private lemma wi(k:ℕ)(a:9<=k)(q:F[X])(t:ℕ)(c:5<=t)(e:t<9):
 (q^(2^k)).coeff (2^t)=0:=by
 by_contra d
 obtain⟨r,hr,_⟩:=uiL _ _ _ d
 have f:=wn t c e
 have b:512<=2^k:=Nat.pow_le_pow_right (by decide:0<2) a
 have h:r≠0:=by intro z;rw[z,zero_mul] at hr;omega
 have:=Nat.le_mul_of_pos_left (2^k) (Nat.pos_of_ne_zero h)
 omega
variable (η:BF64 →+* F)
local notation "Hi" => linear η Os
local notation "Lo" => linear η Qm
private def H:List BF64:=[iU 9959144423440614003,iU 6308273566375083937,iU 6097963848548429257,iU 4358875223550155960]
private lemma wj(f:Frame S 512 4096 Hi Lo p)
 (e:S.e.natDegree=0)(d:p.natDegree<=8):
 acv η 5 H (S.J^2)≠0/\acv η 5 H S.J=0/\acv η 5 H S.U=0/\acv η 5 H (S.U^2)=0:=by
 obtain⟨z,hz⟩:=natDegree_eq_zero.mp e
 have t:z≠0:=by intro h;apply f.en;rw[<-hz,h,map_zero]
 have o:acv η 5 H (Hi^(2^1))=1:=by
  rw[ujc,ui0,show dot 5 H (shift 1 Os)=1 by decide+kernel,map_one]
 have r:acv η 5 H Hi=0:=by
  rw[ui0,show dot 5 H Os=0 by decide+kernel,map_zero]
 have s:acv η 5 H Lo=0:=by
  rw[ui0,show dot 5 H Qm=0 by decide+kernel,map_zero]
 have a (q:F[X])(h:q.natDegree<2^5):acv η 5 H q=0:=by
  rw[<-aJP η 5 H]
  apply aLq
  intro m g _
  rw[coeff_eq_zero_of_natDegree_lt (h.trans_le (Nat.pow_le_pow_right oQ g)),coeff_zero]
 have b (k:ℕ)(hk:9<=k):acv η 5 H (p^(2^k))=0:=by
  rw[<-aJP η 5 H]
  apply aLq
  intro m g c
  change m<5+4 at c
  rw[wi k hk p m oT oT,coeff_zero]
 have j:S.J=C z*Hi+p:=by rw[f.ej,<-hz,mul_comm]
 have l:S.U=C (z^512)*Lo+p^(2^9):=by rw[f.eu,<-hz,f.len,map_pow,mul_comm Lo,show (2:ℕ)^9=512 by decide]
 refine⟨?_,?_,?_,?_⟩
 ·rw[j,show (2:ℕ)=2^1 by decide,add_pow_char_pow _ _ 2,mul_pow,<-map_pow,awk,auM,o,
    a _ (by rw[natDegree_pow];omega),add_zero,mul_one]
  exact pow_ne_zero _ t
 ·rw[j,awk,auM,r,a _ oT,mul_zero,add_zero]
 ·rw[l,awk,auM,s,b 9 le_rfl,mul_zero,add_zero]
 ·have n:acv η 5 H (Lo^(2^1))=0:=by
   rw[ujc,ui0,show dot 5 H (shift 1 Qm)=0 by decide+kernel,map_zero]
  change acv η 5 H (S.U^(2^1))=0
  rw[l,add_pow_char_pow _ _ 2,mul_pow,<-map_pow,<-pow_mul p,
   awk,auM,n,show (2:ℕ)^9*2^1=2^10 by decide,b 10 oQ,mul_zero,add_zero]
private def K:List BF64:=[iU 3227057134488530523,iU 6552194486264937417,iU 3691073527086031813]
private lemma wo(f:Frame S 512 4096 Hi Lo p)
 (e:S.e.natDegree=0)(d:p.natDegree<=16):
 acv η 6 K (S.J^2)≠0/\acv η 6 K S.J=0/\acv η 6 K S.U=0:=by
 obtain⟨z,hz⟩:=natDegree_eq_zero.mp e
 have s:z≠0:=by intro h;apply f.en;rw[<-hz,h,map_zero]
 have l:acv η 6 K (Hi^(2^1))=1:=by
  rw[ujc,ui0,show dot 6 K (shift 1 Os)=1 by decide+kernel,map_one]
 have n:acv η 6 K Hi=0:=by
  rw[ui0,show dot 6 K Os=0 by decide+kernel,map_zero]
 have o:acv η 6 K Lo=0:=by
  rw[ui0,show dot 6 K Qm=0 by decide+kernel,map_zero]
 have a (q:F[X])(h:q.natDegree<2^6):acv η 6 K q=0:=by
  rw[<-aJP η 6 K]
  apply aLq
  intro m g _
  rw[coeff_eq_zero_of_natDegree_lt (h.trans_le (Nat.pow_le_pow_right oQ g)),coeff_zero]
 have b (k:ℕ)(hk:9<=k):acv η 6 K (p^(2^k))=0:=by
  rw[<-aJP η 6 K]
  apply aLq
  intro m g c
  change m<6+3 at c
  rw[wi k hk p m oT oT,coeff_zero]
 have j:S.J=C z*Hi+p:=by rw[f.ej,<-hz,mul_comm]
 have r:S.U=C (z^512)*Lo+p^(2^9):=by rw[f.eu,<-hz,f.len,map_pow,mul_comm Lo,show (2:ℕ)^9=512 by decide]
 refine⟨?_,?_,?_⟩
 ·rw[j,show (2:ℕ)=2^1 by decide,add_pow_char_pow _ _ 2,mul_pow,<-map_pow,awk,auM,l,
    a _ (by rw[natDegree_pow];omega),add_zero,mul_one]
  exact pow_ne_zero _ s
 ·rw[j,awk,auM,n,a _ oT,mul_zero,add_zero]
 ·rw[r,awk,auM,o,b 9 le_rfl,mul_zero,add_zero]
private def L(q:F[X]):Prop:= ∀ j,256<j->q.coeff j≠0->512∣j
private lemma L.mix(x:L p)(y:L q)(z:F):L (p+C z*q):=by
 intro j a b
 by_cases e:p.coeff j=0
 ·rw[coeff_add,coeff_C_mul,e,zero_add] at b
  exact y _ a (right_ne_zero_of_mul b)
 exact x _ a e
private lemma L.aIM(x:L p){j:ℕ}(b:512<j)(a:(p^2).coeff j≠0):
  512∣j:=by
 obtain⟨r,hr,nr⟩:=uiL p 1 j a
 have:=x r oT nr
 omega
private lemma we(f:Frame S 512 4096 Hi Lo p)(e:S.e.natDegree=0)(d:p.natDegree<=16):
 L S.J/\L S.U:=by
 constructor
 ·intro j c a
  obtain⟨k,hk⟩:=wp f e (ueW η Os) oT a
  have b:9<=k:=by
   by_contra! l
   have h:2^k<=256:=Nat.pow_le_pow_right (by decide:0<2) (show k<=8 by omega)
   omega
  rw[hk]
  exact pow_dvd_pow (2:ℕ) b
 intro j c a
 have g:(Lo).natDegree<=256:=ujC η _ 8 oQ
 exact wr f e (i:=9) oQ oT a
private lemma wf{i:ℕ}{v:List BF64}(y:acv η i v p≠0):2^i<=p.natDegree:=by
 by_contra! a
 apply y
 rw[<-aJP η i v]
 apply aLq
 intro m b _
 rw[coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le a (Nat.pow_le_pow_right oQ ‹i<=m›)),coeff_zero]
private lemma wg(b:GQ S 0 0 c p)(d:c<p.natDegree)
 (M:ℕ)(e:p.natDegree+c<=M)(a:S.ℓ=512):Pb S M:=by
 apply FU (Q b rfl oT) (flat S) (flat S) 1 0 0 c 1 _ oQ oT
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have l:i.val=0\/i.val=1:=by omega
  have r:i'.val=0\/i'.val=1:=by omega
  rcases l with l|l<;>rcases r with r|r<;>simp only[l,r,zero_mul,one_mul,add_zero] at eq<;>
   ext<;>dsimp only<;>omega
 ·omega
 ·omega
private lemma wh{M a b:ℕ}(o:0<a)(p:Nat.Coprime a b)(w:M<a)
  {i u j m:ℕ}(n:j<=M)(g:m<=M)(h:i*a+j*b=u*a+m*b):j=m:=by
 have e:∀ {x f y d:ℕ},y<=d->y<=M->d<=M->x*a+y*b=f*a+d*b->y=d:=by
  intro x f y d c A t r
  have l:(d-y)*b=(x-f)*a:=by
   have z:f<=x:=by
    by_contra k;push Not at k
    have v:x*a+y*b<f*a+d*b:=
     add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right k o) (Nat.mul_le_mul_right b c)
    omega
   rw[Nat.sub_mul,Nat.sub_mul];omega
  have q:a∣d-y:=p.dvd_of_dvd_mul_right ⟨x-f,by rw[l,mul_comm]⟩
  rcases Nat.eq_zero_or_pos (d-y) with B|s
  ·omega
  ·exact absurd (Nat.le_of_dvd s q) oT
 rcases le_total j m with c|c
 ·exact e c n g h
 ·exact(e c g n h.symm).symm
private lemma G{m n k t w d a b:ℕ}
    (y:0<d)(p:0<a)(q:0<b)(A:t=a*d)(o:w=b*d)
    (s:k<d)(r:Nat.Coprime a b)(h:n<a\/m<b):
    Function.Injective (fun z:Fin (m+1)×Fin (n+1)×Fin (0+1)×Fin (k+1)=>
      z.1.val*t+z.2.1.val*w+z.2.2.1.val*0+z.2.2.2.val):=by
  rintro⟨i,j,u,x⟩ ⟨i',j',u',x'⟩ eq
  dsimp only at eq
  rw[A,o,mul_zero,add_zero,mul_zero,add_zero,<- mul_assoc,<- mul_assoc,<- add_mul,<- mul_assoc,<- mul_assoc,<- add_mul] at eq
  have C:x=x':=by
    apply Fin.ext
    have v:=congrArg (· % d) eq
    rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
       Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ x.isLt) s),
       Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ x'.isLt) s)] at v
    exact v
  subst C
  have c:i.val*a+j.val*b=i'.val*a+j'.val*b:=
    Nat.eq_of_mul_eq_mul_right y (Nat.add_right_cancel eq)
  have B:u=u':=Fin.ext oT
  subst B
  rcases h with l|g
  ·have f:j=j':=Fin.ext (wh p r l (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ j'.isLt) c)
   subst f
   have e:i=i':=Fin.ext (Nat.eq_of_mul_eq_mul_right p (Nat.add_right_cancel c))
   subst e;rfl
  ·have e:i=i':=Fin.ext (wh q r.symm g (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ i'.isLt)
     (by rw[add_comm (j.val*b),add_comm (j'.val*b)];exact c))
   subst e
   have f:j=j':=Fin.ext (Nat.eq_of_mul_eq_mul_right q (Nat.add_left_cancel c))
   subst f;rfl
private lemma wl(u:abG S 0 512 0 (512*0) 4096){n:ℕ}(v:abG S 0 0 16 0 n)
 (c:S.ℓ=512)(h:1024<n)(g:n<4096)(f:512∣n)(j:n≠2048)
 :Pb S 1084:=by
 have e:n=1536\/n=2560\/n=3072\/n=3584:=by omega
 rcases e with rfl|rfl|rfl|rfl
 ·apply FU u v (flat S) 74 7 0 510 492 _ oQ (by rw[c];decide)
  ·exact G (d:=512) (a:=8) (b:=3) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·decide
  ·decide
 ·apply FU u v (flat S) 76 7 0 509 505 _ oQ (by rw[c];decide)
  ·exact G (d:=512) (a:=8) (b:=5) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·decide
  ·decide
 ·apply FU u v (flat S) 127 3 0 1020 489 _ oQ (by rw[c];decide)
  ·exact G (d:=1024) (a:=4) (b:=3) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·decide
  ·decide
 ·apply FU u v (flat S) 76 7 0 509 505 _ oQ (by rw[c];decide)
  ·exact G (d:=512) (a:=8) (b:=7) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·decide
  ·decide
private lemma wq(u:abG S 0 0 16 0 4096){n:ℕ}(v:abG S 0 0 32 0 n)
 (c:S.ℓ=512)(h:2840<n)(g:n<8192)(f:512∣n)
 (j:n≠4096):Pb S 2872:=by
 have e:n=3072\/n=3584\/n=4608\/n=5120\/n=5632\/n=6144\/n=6656\/n=7168\/n=7680:=by omega
 rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·apply FU u v (flat S) 1 1 0 511 3 _ oQ (by rw[c];decide)
  ·exact G (d:=1024) (a:=4) (b:=3) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·decide
  ·decide
 ·apply FU u v (flat S) 1 1 0 511 3 _ oQ (by rw[c];decide)
  ·exact G (d:=512) (a:=8) (b:=7) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·decide
  ·decide
 ·apply FU u v (flat S) 2 1 0 511 5 _ oQ (by rw[c];decide)
  ·exact G (d:=512) (a:=8) (b:=9) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·decide
  ·decide
 ·apply FU u v (flat S) 2 1 0 511 5 _ oQ (by rw[c];decide)
  ·exact G (d:=1024) (a:=4) (b:=5) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·decide
  ·decide
 ·apply FU u v (flat S) 2 1 0 511 5 _ oQ (by rw[c];decide)
  ·exact G (d:=512) (a:=8) (b:=11) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·decide
  ·decide
 ·apply FU u v (flat S) 2 2 0 1023 8 _ oQ (by rw[c];decide)
  ·exact G (d:=2048) (a:=2) (b:=3) oQ oQ oQ rfl rfl oQ oQ (.inr oQ)
  ·decide
  ·decide
 ·apply FU u v (flat S) 4 2 0 511 11 _ oQ (by rw[c];decide)
  ·exact G (d:=512) (a:=8) (b:=13) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·decide
  ·decide
 ·apply FU u v (flat S) 4 1 0 1023 9 _ oQ (by rw[c];decide)
  ·exact G (d:=1024) (a:=4) (b:=7) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·decide
  ·decide
 ·apply FU u v (flat S) 5 2 0 511 14 _ oQ (by rw[c];decide)
  ·exact G (d:=512) (a:=8) (b:=15) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·decide
  ·decide
private def O(p:F[X]):Prop:=∀ j,512<j->p.coeff j≠0->512∣j
private lemma O.mix(x:O p)(y:L q)(z:F):O (p+C z*q):=by
 intro j b a
 by_cases e:p.coeff j=0
 ·rw[coeff_add,coeff_C_mul,e,zero_add] at a
  exact y _ oT (right_ne_zero_of_mul a)
 exact x _ b e
private lemma O.top(x:O p)(a:512<p.natDegree):512∣p.natDegree:=
 x _ a (N rfl oT)
private lemma L.sq(x:L p):O (p^2):=fun _ a b=>x.aIM a b
private lemma wd{n:ℕ}(u:p.natDegree<=n)(v:q.natDegree<=n)(z:F):
 (p+C z*q).natDegree<=n:=natDegree_add_le _ _ |>.trans (max_le u ((natDegree_C_mul_le _ _).trans v))
private lemma wc{n:ℕ}(u:p.natDegree<=n)(v:q.natDegree<=n)(a:0<n)
 {z:F}(b:(p+C z*q).coeff n=0):(p+C z*q).natDegree<n:=by
 have h:=wd u v z
 exact lt_of_le_of_ne h (fun e=>N e a b)
private lemma wm(f:Frame S 512 4096 Hi Lo p)
 (e:S.e.natDegree=0)(d:p.natDegree<=8)
 (o:abG S 0 512 0 (512*0) 4096)(c:GQ S 0 0 8 S.J)
 (z:F)(l:GQ S 0 0 8 (S.J+C z*S.U))
 (deg:(S.J+C z*S.U).natDegree=2048):Pb S 1084:=by
 let W:=S.J+C z*S.U
 have k:W.natDegree=2048:=deg
 have g:S.J.natDegree=4096:=by rw[f.jd,e]
 obtain⟨a,ha⟩:=wa (N g oQ) (W^2)
 obtain⟨b,hb⟩:=wa (N k oQ) (W^2+C a*S.J)
 let V:=W^2+C a*S.J+C b*W
 have m:GQ S 0 0 16 V:=((l.pow 2).add ((c.scale a).raise oQ)).add ((l.scale b).raise oQ)
 have y:V.natDegree<4096:=by
  have s:(W^2).natDegree=4096:=by rw[natDegree_pow,k]
  have h:=wc s.le g.le oQ ha
  exact wd (show _<=4095 from Nat.le_of_lt_succ h) (show W.natDegree<=4095 by omega) b |>.trans_lt oQ
 obtain⟨sq,dj0,du0,su⟩:=wj η f e d
 have x:acv η 5 H W=0:=by rw[show W=S.J+C z*S.U from rfl,awk,auM,dj0,du0,mul_zero,zero_add]
 have v:acv η 5 H (W^2)≠0:=by
  unfold W
  change acv η 5 H ((S.J+C z*S.U)^(2^1))≠0
  rw[add_pow_char_pow _ _ 2,mul_pow,<-map_pow,awk,auM,
   show (2:ℕ)^1=2 by decide,su,mul_zero,add_zero]
  exact sq
 have w:acv η 5 H V≠0:=by
  unfold V
  rw[awk,awk,auM,auM,dj0,x,mul_zero,mul_zero,add_zero,add_zero]
  exact v
 have B:32<=V.natDegree:=wf η w
 obtain⟨j,uy⟩:=we η f e oT
 have n:L W:=j.mix uy z
 have A:O V:=(n.sq.mix j a).mix n b
 by_cases t:V.natDegree<=1024
 ·exact wg m oT _ oT f.len
 have q:=A.top oT
 have u:V.natDegree≠2048:=fun r=>N r oQ hb
 exact wl o (Q m rfl oT) f.len
   oT y q u
lemma fw9(f:Frame S 512 4096 Hi Lo p)
 (e:S.e.natDegree=0)(dy:S.U.natDegree=4096):Pb S 1084:=by
 have k:S.J.natDegree=4096:=by rw[f.jd,e]
 have d:p.natDegree<=8:=by have t:=f.top;omega
 obtain⟨pack,_,pu,_⟩:=f.pack (c:=8) oT
 have a:=wb pack e f.en
 have g:=(f.ae1 e (T:=4096) (c:=8) oT oT).2
 obtain⟨z,hz⟩:=wa (N dy oQ) S.J
 let W:=S.J+C z*S.U
 have b:GQ S 0 0 8 W:=a.add (((wb pu e f.en).scale z).raise oQ)
 have o:W.natDegree<4096:=wc k.le dy.le oQ hz
 obtain⟨sq,_,_,su⟩:=wj η f e d
 have n:acv η 5 H (W^2)≠0:=by
  change acv η 5 H ((S.J+C z*S.U)^(2^1))≠0
  rw[add_pow_char_pow _ _ 2,mul_pow,<-map_pow,awk,auM,
   show (2:ℕ)^1=2 by decide,su,mul_zero,add_zero]
  exact sq
 have q:32<=(W^2).natDegree:=wf η n
 rw[natDegree_pow] at q
 by_cases m:W.natDegree<=1024
 ·exact wg b oT _ oT f.len
 obtain⟨j,uy⟩:=we η f e oT
 have r:L W:=j.mix uy z
 have l:512∣W.natDegree:=r _ oT (N rfl oT)
 by_cases h:W.natDegree=2048
 ·exact wm η f e d g a z b h
 exact wl g (Q (b.raise (show 8<=16 by decide)) rfl oT) f.len
   oT o l h
lemma hIb(f:Frame S 512 4096 Hi Lo p)
 (e:S.e.natDegree=0)(dy:S.U.natDegree=8192):Pb S 2872:=by
 have g:S.J.natDegree=4096:=by rw[f.jd,e]
 have d:p.natDegree<=16:=by have t:=f.top;omega
 obtain⟨pack,_,pu,_⟩:=f.pack (c:=16) oT
 have b:=wb pack e f.en
 have l:=Q b g oQ
 obtain⟨z,hz⟩:=wa (N dy oQ) (S.J^2)
 obtain⟨a,ha⟩:=wa (N g oQ) (S.J^2+C z*S.U)
 let V:=S.J^2+C z*S.U+C a*S.J
 have k:GQ S 0 0 32 V:=((b.pow 2).add (((wb pu e f.en).scale z).raise oQ)).add
  ((b.scale a).raise oQ)
 have r:V.natDegree<8192:=by
  have s:(S.J^2).natDegree=8192:=by rw[natDegree_pow,g]
  have h:=wc s.le dy.le oQ hz
  exact wd (show _<=8191 from Nat.le_of_lt_succ h) (show S.J.natDegree<=8191 by omega) a |>.trans_lt oQ
 obtain⟨sq,dj0,du0⟩:=wo η f e d
 have q:acv η 6 K V≠0:=by
  unfold V
  rw[awk,awk,auM,auM,dj0,du0,mul_zero,mul_zero,add_zero,add_zero]
  exact sq
 have v:64<=V.natDegree:=wf η q
 by_cases n:V.natDegree<=2840
 ·exact wg k oT _ oT f.len
 obtain⟨j,uy⟩:=we η f e d
 have u:O V:=(j.sq.mix uy z).mix j a
 have o:V.natDegree≠4096:=fun m=>N m oQ ha
 exact wq l (Q k rfl oT) f.len oT r (u.top oT) o
private def wk:uk4.aSI 6 3 Os:=
 ⟨[iU 16521101737638755413,iU 2422357957737611825,iU 2990545450162614354],
  [iU 522772852359635064,iU 14325103950853898170,iU 11365852732186767204],by decide,by decide,by decide+kernel,by decide+kernel⟩
lemma aLH(f:Frame S 512 4096 Hi Lo p)
  (C:1536<S.U.natDegree)(B:S.U.natDegree<=8192):
  Pb S ((2*S.U.natDegree+400)/5):=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 by_cases r:0<S.e.natDegree
 ·have s:(linear η Os).natDegree=4096:=Kt η Os 12 oQ (by decide+kernel)
  exact Frame.uv6 η wk f s r 7 63 16 176 512 _
   oQ oQ oT oQ oQ oT oQ
 have e:S.e.natDegree=0:=by omega
 by_cases h:p.natDegree=4
 ·by_cases g:p.coeff 3=0
  ·exact unL.aKe (utN.dHH η f e h.le g) oT
  exact unL.aKe (u1Z.apL η f e h g) oT
 by_cases z:p.natDegree=8
 ·exact unL.aKe (fw9 η f e oT) oT
 by_cases q:p.natDegree=16
 ·exact unL.aKe (hIb η f e oT) oT
 by_cases w:p.natDegree=5
 ·obtain⟨u,v⟩:=f.ae1 e (T:=2560) (c:=5) oT oT
  apply FU u v (flat S) 3 6 0 511 27 _ oQ (by rw[f.len];decide)
  ·exact G (d:=512) (a:=8) (b:=5) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·omega
  ·decide
 by_cases x:p.natDegree=6
 ·obtain⟨u,v⟩:=f.ae1 e (T:=3072) (c:=6) oT oT
  apply FU u v (flat S) 6 3 0 1023 27 _ oQ (by rw[f.len];decide)
  ·exact G (d:=1024) (a:=4) (b:=3) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·omega
  ·decide
 by_cases y:p.natDegree=7
 ·obtain⟨u,v⟩:=f.ae1 e (T:=3584) (c:=7) oT oT
  apply FU u v (flat S) 3 4 0 511 19 _ oQ (by rw[f.len];decide)
  ·exact G (d:=512) (a:=8) (b:=7) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·omega
  ·decide
 by_cases A:p.natDegree=9
 ·obtain⟨u,v⟩:=f.ae1 e (T:=4608) (c:=9) oT oT
  apply FU u v (flat S) 3 3 0 511 15 _ oQ (by rw[f.len];decide)
  ·exact G (d:=512) (a:=8) (b:=9) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·omega
  ·decide
 by_cases j:p.natDegree=10
 ·obtain⟨u,v⟩:=f.ae1 e (T:=5120) (c:=10) oT oT
  apply FU u v (flat S) 3 3 0 1023 15 _ oQ (by rw[f.len];decide)
  ·exact G (d:=1024) (a:=4) (b:=5) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·omega
  ·decide
 by_cases k:p.natDegree=11
 ·obtain⟨u,v⟩:=f.ae1 e (T:=5632) (c:=11) oT oT
  apply FU u v (flat S) 3 2 0 511 11 _ oQ (by rw[f.len];decide)
  ·exact G (d:=512) (a:=8) (b:=11) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·omega
  ·decide
 by_cases l:p.natDegree=12
 ·obtain⟨u,v⟩:=f.ae1 e (T:=6144) (c:=12) oT oT
  apply FU u v (flat S) 2 4 0 2047 14 _ oQ (by rw[f.len];decide)
  ·exact G (d:=2048) (a:=2) (b:=3) oQ oQ oQ rfl rfl oQ oQ (.inr oQ)
  ·omega
  ·decide
 by_cases m:p.natDegree=13
 ·obtain⟨u,v⟩:=f.ae1 e (T:=6656) (c:=13) oT oT
  apply FU u v (flat S) 3 2 0 511 11 _ oQ (by rw[f.len];decide)
  ·exact G (d:=512) (a:=8) (b:=13) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·omega
  ·decide
 by_cases n:p.natDegree=14
 ·obtain⟨u,v⟩:=f.ae1 e (T:=7168) (c:=14) oT oT
  apply FU u v (flat S) 3 1 0 1023 7 _ oQ (by rw[f.len];decide)
  ·exact G (d:=1024) (a:=4) (b:=7) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·omega
  ·decide
 by_cases o:p.natDegree=15
 ·obtain⟨u,v⟩:=f.ae1 e (T:=7680) (c:=15) oT oT
  apply FU u v (flat S) 3 1 0 511 7 _ oQ (by rw[f.len];decide)
  ·exact G (d:=512) (a:=8) (b:=15) oQ oQ oQ rfl rfl oQ oQ (.inl oQ)
  ·omega
  ·decide
 omega
lemma a2z(f:Frame S 512 4096 Hi Lo p)(g:0<S.e.natDegree)
  (M c n r:ℕ)(d:max S.e.natDegree p.natDegree<=c)(k:0<r)(j:r<=512)
  (a:28735+n*S.U.natDegree<(M+1)*r)(b:(7*c+64)*r<(n+1)*512):Pb S M:=by
 have h:(linear η Os).natDegree=4096:=Kt η Os 12 oQ (by decide+kernel)
 exact Frame.uv6 η wk f h g 7 63 c n r M
   oQ oQ d k j a oT
lemma jcq(f:Frame S 512 4096 Hi Lo p)
  (x:2304<=S.U.natDegree)(w:S.U.natDegree<=7680):
  Pb S ((S.U.natDegree-(if S.U.natDegree<=3840 then 1370 else 1460))/2):=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have l:(if S.U.natDegree<=3840 then 1370 else 1460:ℕ)<=1460/\(3840<S.U.natDegree\/(if S.U.natDegree<=3840 then 1370 else 1460:ℕ)=1370):=by split<;>omega
 by_cases a:0<S.e.natDegree
 ·by_cases m:S.U.natDegree<=2304
  ·exact a2z η f a _ 4 90 506 oT oQ oQ oT oQ
  by_cases n:S.U.natDegree<=2816
  ·exact a2z η f a _ 5 99 512 oT oQ oQ oT oQ
  by_cases o:S.U.natDegree<=3840
  ·exact a2z η f a _ 7 113 512 oT oQ oQ oT oQ
  by_cases b:S.U.natDegree<=5888
  ·exact a2z η f a _ 11 141 512 oT oQ oQ oT oQ
  exact a2z η f a _ 15 169 512 oT oQ oQ oT oQ
 have e:S.e.natDegree=0:=by omega
 by_cases q:p.natDegree=5
 ·exact unL.aKe (f.hNG e oT) oT
 by_cases r:p.natDegree=6
 ·exact unL.aKe (u1Z.hU3 η f e oT) oT
 by_cases s:p.natDegree=7
 ·exact unL.aKe (f.fxE e oT) oT
 by_cases u:p.natDegree=8
 ·exact unL.aKe (fw9 η f e oT) oT
 by_cases v:p.natDegree=9
 ·exact unL.aKe (f.lVJ e oT) oT
 by_cases c:p.natDegree=10
 ·exact unL.aKe (f.lWB e oT) oT
 by_cases d:p.natDegree=11
 ·exact unL.aKe (f.lWC e oT) oT
 by_cases g:p.natDegree=12
 ·exact unL.aKe (f.lWD e oT) oT
 by_cases h:p.natDegree=13
 ·exact unL.aKe (f.eiG e oT) oT
 by_cases j:p.natDegree=14
 ·exact unL.aKe (f.eiH e oT) oT
 by_cases k:p.natDegree=15
 ·exact unL.aKe (f.eiI e oT) oT
 omega
