import ProximityPrize.SubmissionBinaryLower.GridPlusG69
import ProximityPrize.SubmissionBinaryLower.MassSeedG69
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 3300000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace ut4
variable {F:Type} [Field F] [CharP F 2] {S:Source F}
variable {a b c P D:ℕ} {p q h l:F[X]}
private lemma plain (g:Packed S a b c p)(e:S.e.natDegree=0)(d:S.e≠0):
  Packed S 0 0 c p:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e;have h:z≠0:=by intro f;apply d;rw[<-hz,f,map_zero]
 obtain ⟨W,dw,hw⟩:=g;refine ⟨C (C ((z^a)⁻¹*z^b))*W,(natDegree_C_mul_le _ _).trans dw,?_⟩;intro R _ _ σ x y nil hJ hU he;have v:=hw R σ x y nil hJ hU he;rw[<-hz,eval₂_C] at v
 rw[pow_zero,one_mul,one_mul,map_mul,see_scalar,map_mul,map_pow,mul_assoc,<-v,
  <-map_pow,<-mul_assoc,<-map_mul,inv_mul_cancel₀ (pow_ne_zero _ h),map_one,one_mul]
private lemma axis (b:Packed S 0 0 c p) {n:ℕ}(a:p.natDegree=n)(e:0<n):
  Axis S 0 0 c 0 n:=by
 have d:p≠0:=by intro z;rw[z,natDegree_zero] at a;omega
 exact ⟨⟨1,one_ne_zero,natDegree_one,by simpa using (Packed.const S 1).raise (Nat.zero_le c)⟩,
     ⟨p,d,by omega,b⟩⟩
private lemma trim {n:ℕ}(a:q.coeff n≠0)(p:F[X]):
  ∃ z:F,(p+C z*q).coeff n=0:=by
 exact ⟨-p.coeff n/q.coeff n,by rw[coeff_add,coeff_C_mul,div_mul_cancel₀ _ a,add_neg_cancel]⟩
private lemma topHit {n:ℕ}(b:p.natDegree=n)(a:0<n):p.coeff n≠0:=by
 subst n;apply leadingCoeff_ne_zero.mpr;intro z;rw[z,natDegree_zero] at a;omega
private lemma jbit (f:Frame S P D h l p)(e:S.e.natDegree=0)(sp:Sparse h) {j:ℕ}(b:p.natDegree<j)(a:S.J.coeff j≠0):∃ k,j=2^k:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e;rw[f.ej,<-hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt b,add_zero] at a;exact sp j (by omega) (left_ne_zero_of_mul a)
private lemma ubit (f:Frame S P D h l p)(e:S.e.natDegree=0)
  {i:ℕ}(a:P=2^i) {j:ℕ}(d:l.natDegree<j)(b:S.U.coeff j≠0):P∣j:=by
 have c:(l*S.e^S.ℓ).natDegree<j:=natDegree_mul_le.trans_lt (by rw[natDegree_pow,e];omega)
 rw[f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt c,zero_add,f.len,a] at b;obtain ⟨k,hk,_⟩:=uiL _ _ _ b;exact ⟨k,by rw[a,hk,Nat.mul_comm]⟩
private lemma winPower (t:ℕ)(b:5<=t)(a:t<9):32<=2^t /\ 2^t<512:=
 ⟨Nat.pow_le_pow_right (by decide:0<2) b,Nat.pow_lt_pow_right (by decide:1<2) a⟩
private lemma vanished (k:ℕ)(a:9<=k)(q:F[X])(t:ℕ)(b:5<=t)(c:t<9):
 (q^(2^k)).coeff (2^t)=0:=by
 by_contra ne
 obtain ⟨r,hr,_⟩:=uiL _ _ _ ne;have e:=winPower t b c;have d:512<=2^k:=Nat.pow_le_pow_right (by decide:0<2) a
 have h:r≠0:=by intro z;rw[z,zero_mul] at hr;omega
 have:=Nat.le_mul_of_pos_left (2^k) (Nat.pos_of_ne_zero h);omega
variable (η:BF64 →+* F)
local notation "Hi" => linear η high7
local notation "Lo" => linear η low7
private def vec5:List BF64:=[elt 0x8a35fd1659fd8273,elt 0x578b7d62cdc5ffa1,elt 0x54a051cfd5e72dc9,elt 0x3c7dd5ebe7f55cb8]
private lemma read5 (f:Frame S 512 4096 Hi Lo p)(e:S.e.natDegree=0)(d:p.natDegree<=8) :
 readVec η 5 vec5 (S.J^2)≠0 /\ readVec η 5 vec5 S.J=0 /\ readVec η 5 vec5 S.U=0 /\ readVec η 5 vec5 (S.U^2)=0:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e;have l:z≠0:=by intro h;apply f.en;rw[<-hz,h,map_zero]
 have g:readVec η 5 vec5 (Hi^(2^1))=1:=by
  rw[ujc,ui0,show dot 5 vec5 (shift 1 high7)=1 by decide +kernel,map_one]
 have i:readVec η 5 vec5 Hi=0:=by
  rw[ui0,show dot 5 vec5 high7=0 by decide +kernel,map_zero]
 have j:readVec η 5 vec5 Lo=0:=by
  rw[ui0,show dot 5 vec5 low7=0 by decide +kernel,map_zero]
 have a (q:F[X]) (h:q.natDegree<2^5) : readVec η 5 vec5 q=0:=by
  rw[<-read_zero η 5 vec5];apply read_agree;intro m hm _;rw[coeff_eq_zero_of_natDegree_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hm)),coeff_zero]
 have b (k:ℕ) (hk:9<=k):readVec η 5 vec5 (p^(2^k))=0:=by
  rw[<-read_zero η 5 vec5];apply read_agree;intro m hm hm';change m<5+4 at hm';rw[vanished k hk p m (by omega) (by omega),coeff_zero]
 have c:S.J=C z*Hi+p:=by rw[f.ej,<-hz,mul_comm]
 have us:S.U=C (z^512)*Lo+p^(2^9):=by rw[f.eu,<-hz,f.len,map_pow,mul_comm Lo,show (2:ℕ)^9=512 by decide]
 refine ⟨?_,?_,?_,?_⟩
 .rw[c,show (2:ℕ)=2^1 by decide,add_pow_char_pow _ _ 2,mul_pow,<-map_pow,read_add,read_scale,g,
    a _ (by rw[natDegree_pow];omega),add_zero,mul_one]
  exact pow_ne_zero _ l
 .rw[c,read_add,read_scale,i,a _ (by omega),mul_zero,add_zero]
 .rw[us,read_add,read_scale,j,b 9 le_rfl,mul_zero,add_zero]
 .have h2:readVec η 5 vec5 (Lo^(2^1))=0:=by
   rw[ujc,ui0,show dot 5 vec5 (shift 1 low7)=0 by decide +kernel,map_zero]
  change readVec η 5 vec5 (S.U^(2^1))=0
  rw[us,add_pow_char_pow _ _ 2,mul_pow,<-map_pow,<-pow_mul p,
   read_add,read_scale,h2,show (2:ℕ)^9*2^1=2^10 by decide,b 10 (by decide),mul_zero,add_zero]
private def vec6:List BF64:=[elt 0x2cc8cf5dbb142e5b,elt 0x5aee122b95183bc9,elt 0x333953d115cfa3c5]
private lemma read6 (f:Frame S 512 4096 Hi Lo p)(e:S.e.natDegree=0)(d:p.natDegree<=16) :
 readVec η 6 vec6 (S.J^2)≠0 /\ readVec η 6 vec6 S.J=0 /\ readVec η 6 vec6 S.U=0:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e;have l:z≠0:=by intro h;apply f.en;rw[<-hz,h,map_zero]
 have g:readVec η 6 vec6 (Hi^(2^1))=1:=by
  rw[ujc,ui0,show dot 6 vec6 (shift 1 high7)=1 by decide +kernel,map_one]
 have i:readVec η 6 vec6 Hi=0:=by
  rw[ui0,show dot 6 vec6 high7=0 by decide +kernel,map_zero]
 have j:readVec η 6 vec6 Lo=0:=by
  rw[ui0,show dot 6 vec6 low7=0 by decide +kernel,map_zero]
 have a (q:F[X]) (h:q.natDegree<2^6) : readVec η 6 vec6 q=0:=by
  rw[<-read_zero η 6 vec6];apply read_agree;intro m hm _;rw[coeff_eq_zero_of_natDegree_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hm)),coeff_zero]
 have c (k:ℕ) (hk:9<=k):readVec η 6 vec6 (p^(2^k))=0:=by
  rw[<-read_zero η 6 vec6];apply read_agree;intro m hm hm';change m<6+3 at hm';rw[vanished k hk p m (by omega) (by omega),coeff_zero]
 have b:S.J=C z*Hi+p:=by rw[f.ej,<-hz,mul_comm]
 have us:S.U=C (z^512)*Lo+p^(2^9):=by rw[f.eu,<-hz,f.len,map_pow,mul_comm Lo,show (2:ℕ)^9=512 by decide]
 refine ⟨?_,?_,?_⟩
 .rw[b,show (2:ℕ)=2^1 by decide,add_pow_char_pow _ _ 2,mul_pow,<-map_pow,read_add,read_scale,g,
    a _ (by rw[natDegree_pow];omega),add_zero,mul_one]
  exact pow_ne_zero _ l
 .rw[b,read_add,read_scale,i,a _ (by omega),mul_zero,add_zero]
 .rw[us,read_add,read_scale,j,c 9 le_rfl,mul_zero,add_zero]
private def Lattice (q:F[X]):Prop:=∀ j,256<j -> q.coeff j≠0 -> 512∣j
private lemma Lattice.mix (x:Lattice p)(y:Lattice q)(z:F):Lattice (p+C z*q):=by
 intro j lo nz
 by_cases e:p.coeff j=0
 .rw[coeff_add,coeff_C_mul,e,zero_add] at nz
  exact y _ lo (right_ne_zero_of_mul nz)
 exact x _ lo e
private lemma Lattice.square (x:Lattice p) {j:ℕ}(b:512<j)(a:(p^2).coeff j≠0) :
  512∣j:=by
 obtain ⟨r,hr,nr⟩:=uiL p 1 j a;have:=x r (by omega) nr
 omega
private lemma lattices (f:Frame S 512 4096 Hi Lo p)(e:S.e.natDegree=0)(d:p.natDegree<=16):
 Lattice S.J /\ Lattice S.U:=by
 constructor
 .intro j lo nz
  obtain ⟨k,hk⟩:=jbit f e (ueW η high7) (by omega) nz
  have a:9<=k:=by
   by_contra! lt
   have h:2^k<=256:=Nat.pow_le_pow_right (by decide:0<2) (show k<=8 by omega)
   omega
  rw[hk];exact pow_dvd_pow (2:ℕ) a
 intro j lo nz;have b:(Lo).natDegree<=256:=ujC η _ 8 (by decide)
 exact ubit f e (i:=9) (by decide) (by omega) nz
private lemma read_pos {i:ℕ} {v:List BF64}(y:readVec η i v p≠0):2^i<=p.natDegree:=by
 by_contra! bad
 apply y;rw[<-read_zero η i v];apply read_agree;intro m hm _;rw[coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le bad (Nat.pow_le_pow_right (by decide) ‹i<=m›)),coeff_zero]
private lemma smallCut (a:Packed S 0 0 c p)(d:c<p.natDegree)(M:ℕ)(e:p.natDegree+c<=M)(b:S.ℓ=512) : Cut S M:=by
 apply grid (axis a rfl (by omega)) (flat S) (flat S) 1 0 0 c 1 _ (by decide) (by omega)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;have l:i.val=0\/i.val=1:=by omega
  have r:i'.val=0\/i'.val=1:=by omega
  rcases l with l|l <;> rcases r with r|r <;> simp only[l,r,zero_mul,one_mul,add_zero] at eq <;>
   ext<;>dsimp only<;>omega
 .omega
 .omega
private lemma uAze (u:Axis S 0 512 0 (512*0) 4096) {n:ℕ}(v:Axis S 0 0 16 0 n)(a:S.ℓ=512)(f:1024<n)(e:n<4096)(d:512∣n)(g:n≠2048)
 :Cut S 1084:=by
 have c:n=1536\/n=2560\/n=3072\/n=3584:=by omega
 rcases c with rfl|rfl|rfl|rfl
 .apply grid u v (flat S) 74 7 0 510 492 _ (by decide) (by rw[a];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;have b:8*i.val+3*j.val=8*i'.val+3*j'.val:=by omega
   ext <;> dsimp only <;> omega
  .decide
  .decide
 .apply grid u v (flat S) 76 7 0 509 505 _ (by decide) (by rw[a];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;have b:8*i.val+5*j.val=8*i'.val+5*j'.val:=by omega
   ext <;> dsimp only <;> omega
  .decide
  .decide
 .apply grid u v (flat S) 127 3 0 1020 489 _ (by decide) (by rw[a];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;have b:8*i.val+6*j.val=8*i'.val+6*j'.val:=by omega
   ext <;> dsimp only <;> omega
  .decide
  .decide
 .apply grid u v (flat S) 76 7 0 509 505 _ (by decide) (by rw[a];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;have b:8*i.val+7*j.val=8*i'.val+7*j'.val:=by omega
   ext <;> dsimp only <;> omega
  .decide
  .decide
private lemma uCMu (u:Axis S 0 0 16 0 4096) {n:ℕ}(v:Axis S 0 0 32 0 n)(a:S.ℓ=512)(e:2840<n)(d:n<8192)(c:512∣n)(no:n≠4096):Cut S 2872:=by
 have b:n=3072\/n=3584\/n=4608\/n=5120\/n=5632\/n=6144\/n=6656\/n=7168\/n=7680:=by omega
 rcases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 .apply grid u v (flat S) 1 1 0 511 3 _ (by decide) (by rw[a];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext <;> dsimp only <;> omega
  .decide
  .decide
 .apply grid u v (flat S) 1 1 0 511 3 _ (by decide) (by rw[a];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext <;> dsimp only <;> omega
  .decide
  .decide
 .apply grid u v (flat S) 2 1 0 511 5 _ (by decide) (by rw[a];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext <;> dsimp only <;> omega
  .decide
  .decide
 .apply grid u v (flat S) 2 1 0 511 5 _ (by decide) (by rw[a];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext <;> dsimp only <;> omega
  .decide
  .decide
 .apply grid u v (flat S) 2 1 0 511 5 _ (by decide) (by rw[a];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext <;> dsimp only <;> omega
  .decide
  .decide
 .apply grid u v (flat S) 2 2 0 1023 8 _ (by decide) (by rw[a];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext <;> dsimp only <;> omega
  .decide
  .decide
 .apply grid u v (flat S) 4 2 0 511 11 _ (by decide) (by rw[a];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext <;> dsimp only <;> omega
  .decide
  .decide
 .apply grid u v (flat S) 4 1 0 1023 9 _ (by decide) (by rw[a];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext <;> dsimp only <;> omega
  .decide
  .decide
 .apply grid u v (flat S) 5 2 0 511 14 _ (by decide) (by rw[a];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext <;> dsimp only <;> omega
  .decide
  .decide
private def Upper (p:F[X]):Prop:=∀ j,512<j -> p.coeff j≠0 -> 512∣j
private lemma Upper.mix (x:Upper p)(y:Lattice q)(z:F):Upper (p+C z*q):=by
 intro j lo nz
 by_cases e:p.coeff j=0
 .rw[coeff_add,coeff_C_mul,e,zero_add] at nz
  exact y _ (by omega) (right_ne_zero_of_mul nz)
 exact x _ lo e
private lemma Upper.top (x:Upper p)(a:512<p.natDegree):512∣p.natDegree:=
 x _ a (topHit rfl (by omega))
private lemma Lattice.sq (x:Lattice p):Upper (p^2):=fun _ lo nz=>x.square lo nz
private lemma mix_bound {n:ℕ}(u:p.natDegree<=n)(v:q.natDegree<=n)(z:F) :
 (p+C z*q).natDegree<=n:=natDegree_add_le _ _ |>.trans (max_le u ((natDegree_C_mul_le _ _).trans v))
private lemma trim_bound {n:ℕ}(u:p.natDegree<=n)(v:q.natDegree<=n)(a:0<n)
 {z:F}(b:(p+C z*q).coeff n=0) : (p+C z*q).natDegree<n:=by
 have h:=mix_bound u v z;exact lt_of_le_of_ne h (fun e=>topHit e a b)
private lemma cutSecond (f:Frame S 512 4096 Hi Lo p)(e:S.e.natDegree=0)(d:p.natDegree<=8)(n:Axis S 0 512 0 (512*0) 4096)(m:Packed S 0 0 8 S.J)(z:F)(i:Packed S 0 0 8 (S.J+C z*S.U))(deg:(S.J+C z*S.U).natDegree=2048):Cut S 1084:=by
 let W:=S.J+C z*S.U;have g:W.natDegree=2048:=deg;have c:S.J.natDegree=4096:=by rw[f.jd,e]
 obtain ⟨a,ha⟩:=trim (topHit c (by decide)) (W^2)
 obtain ⟨b,hb⟩:=trim (topHit g (by decide)) (W^2+C a*S.J)
 let V:=W^2+C a*S.J+C b*W;have k:Packed S 0 0 16 V:=((i.pow 2).add ((m.scale a).raise (by decide))).add ((i.scale b).raise (by decide))
 have v:V.natDegree<4096:=by
  have s:(W^2).natDegree=4096:=by rw[natDegree_pow,g]
  have h:=trim_bound s.le c.le (by decide) ha
  exact mix_bound (show _<=4095 from Nat.le_of_lt_succ h) (show W.natDegree<=4095 by omega) b |>.trans_lt (by decide)
 obtain ⟨sq,dj0,du0,su⟩:=read5 η f e d;have t:readVec η 5 vec5 W=0:=by rw[show W=S.J+C z*S.U from rfl,read_add,read_scale,dj0,du0,mul_zero,zero_add]
 have nu:readVec η 5 vec5 (W^2)≠0:=by
  unfold W;change readVec η 5 vec5 ((S.J+C z*S.U)^(2^1))≠0
  rw[add_pow_char_pow _ _ 2,mul_pow,<-map_pow,read_add,read_scale,
   show (2:ℕ)^1=2 by decide,su,mul_zero,add_zero]
  exact sq
 have r:readVec η 5 vec5 V≠0:=by
  unfold V;rw[read_add,read_add,read_scale,read_scale,dj0,t,mul_zero,mul_zero,add_zero,add_zero];exact nu
 have y:32<=V.natDegree:=read_pos η r;obtain ⟨j,uy⟩:=lattices η f e (by omega)
 have l:Lattice W:=j.mix uy z;have w:Upper V:=(l.sq.mix j a).mix l b
 by_cases x:V.natDegree<=1024
 .exact smallCut k (by omega) _ (by omega) f.len
 have o:=w.top (by omega)
 have q:V.natDegree≠2048:=fun eq=>topHit eq (by decide) hb
 exact uAze n (axis k rfl (by omega)) f.len
   (by omega) v o q
lemma uAsp (f:Frame S 512 4096 Hi Lo p)(e:S.e.natDegree=0)(dy:S.U.natDegree=4096):Cut S 1084:=by
 have h:S.J.natDegree=4096:=by rw[f.jd,e]
 have d:p.natDegree<=8:=by have t:=f.top;omega
 obtain ⟨pack,_,pu,_⟩:=f.pack (c:=8) (by omega)
 have a:=plain pack e f.en;have b:=(f.axes e (T:=4096) (c:=8) (by omega) (by omega)).2
 obtain ⟨z,hz⟩:=trim (topHit dy (by decide)) S.J
 let W:=S.J+C z*S.U;have pk:Packed S 0 0 8 W:=a.add (((plain pu e f.en).scale z).raise (by decide))
 have k:W.natDegree<4096:=trim_bound h.le dy.le (by decide) hz
 obtain ⟨sq,_,_,su⟩:=read5 η f e d
 have nu:readVec η 5 vec5 (W^2)≠0:=by
  change readVec η 5 vec5 ((S.J+C z*S.U)^(2^1))≠0
  rw[add_pow_char_pow _ _ 2,mul_pow,<-map_pow,read_add,read_scale,
   show (2:ℕ)^1=2 by decide,su,mul_zero,add_zero]
  exact sq
 have wl:32<=(W^2).natDegree:=read_pos η nu;rw[natDegree_pow] at wl
 by_cases m:W.natDegree<=1024
 .exact smallCut pk (by omega) _ (by omega) f.len
 obtain ⟨j,uy⟩:=lattices η f e (by omega)
 have l:Lattice W:=j.mix uy z;have i:512∣W.natDegree:=l _ (by omega) (topHit rfl (by omega))
 by_cases g:W.natDegree=2048
 .exact cutSecond η f e d b a z pk g
 exact uAze b (axis (pk.raise (show 8<=16 by decide)) rfl (by omega)) f.len
   (by omega) k i g
lemma uAsq (f:Frame S 512 4096 Hi Lo p)(e:S.e.natDegree=0)(dy:S.U.natDegree=8192):Cut S 2872:=by
 have g:S.J.natDegree=4096:=by rw[f.jd,e]
 have d:p.natDegree<=16:=by have t:=f.top;omega
 obtain ⟨pack,_,pu,_⟩:=f.pack (c:=16) (by omega)
 have b:=plain pack e f.en;have i:=axis b g (by decide)
 obtain ⟨z,hz⟩:=trim (topHit dy (by decide)) (S.J^2)
 obtain ⟨a,ha⟩:=trim (topHit g (by decide)) (S.J^2+C z*S.U)
 let V:=S.J^2+C z*S.U+C a*S.J
 have pk:Packed S 0 0 32 V:=((b.pow 2).add (((plain pu e f.en).scale z).raise (by decide))).add
  ((b.scale a).raise (by decide))
 have m:V.natDegree<8192:=by
  have s:(S.J^2).natDegree=8192:=by rw[natDegree_pow,g]
  have h:=trim_bound s.le dy.le (by decide) hz
  exact mix_bound (show _<=8191 from Nat.le_of_lt_succ h) (show S.J.natDegree<=8191 by omega) a |>.trans_lt (by decide)
 obtain ⟨sq,dj0,du0⟩:=read6 η f e d
 have l:readVec η 6 vec6 V≠0:=by
  unfold V;rw[read_add,read_add,read_scale,read_scale,dj0,du0,mul_zero,mul_zero,add_zero,add_zero];exact sq
 have q:64<=V.natDegree:=read_pos η l
 by_cases o:V.natDegree<=2840
 .exact smallCut pk (by omega) _ (by omega) f.len
 obtain ⟨j,uy⟩:=lattices η f e d;have n:Upper V:=(j.sq.mix uy z).mix j a;have k:V.natDegree≠4096:=fun eq=>topHit eq (by decide) ha
 exact uCMu i (axis pk rfl (by omega)) f.len (by omega) m (n.top (by omega)) k
private def uASR:uk4.Certificate 6 3 high7:=
 ⟨[elt 0xe546be7f720bfc55,elt 0x219df1ba75ca8231,elt 0x29808d3e099a7052],
  [elt 0x7414323b31d2078,elt 0xc6ccfe254930ffba,elt 0x9dbb9ed74f652f64],by decide,by decide,by decide +kernel,by decide +kernel⟩
lemma across (f:Frame S 512 4096 Hi Lo p)(lo:1536<S.U.natDegree)(hi:S.U.natDegree<=8192):
  Cut S ((2*S.U.natDegree+400)/5):=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 by_cases d:0<S.e.natDegree
 .have g:(linear η high7).natDegree=4096:=udv η high7 12 (by decide) (by decide +kernel)
  exact Frame.uv6 η uASR f g d 7 63 16 176 512 _
   (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
 have e:S.e.natDegree=0:=by omega
 by_cases b:p.natDegree=4
 .by_cases a:p.coeff 3=0
  .exact unL.relax (utN.rank74 η f e b.le a) (by omega)
  exact unL.relax (u1Z.cut74 η f e b a) (by omega)
 by_cases z:p.natDegree=8
 .exact unL.relax (uAsp η f e (by omega)) (by omega)
 by_cases r:p.natDegree=16
 .exact unL.relax (uAsq η f e (by omega)) (by omega)
 by_cases s:p.natDegree=5
 .obtain ⟨u,v⟩:=f.axes e (T:=2560) (c:=5) (by omega) (by omega)
  apply grid u v (flat S) 3 6 0 511 27 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases w:p.natDegree=6
 .obtain ⟨u,v⟩:=f.axes e (T:=3072) (c:=6) (by omega) (by omega)
  apply grid u v (flat S) 6 3 0 1023 27 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases y:p.natDegree=7
 .obtain ⟨u,v⟩:=f.axes e (T:=3584) (c:=7) (by omega) (by omega)
  apply grid u v (flat S) 3 4 0 511 19 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases d9:p.natDegree=9
 .obtain ⟨u,v⟩:=f.axes e (T:=4608) (c:=9) (by omega) (by omega)
  apply grid u v (flat S) 3 3 0 511 15 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases h:p.natDegree=10
 .obtain ⟨u,v⟩:=f.axes e (T:=5120) (c:=10) (by omega) (by omega)
  apply grid u v (flat S) 3 3 0 1023 15 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases l:p.natDegree=11
 .obtain ⟨u,v⟩:=f.axes e (T:=5632) (c:=11) (by omega) (by omega)
  apply grid u v (flat S) 3 2 0 511 11 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases m:p.natDegree=12
 .obtain ⟨u,v⟩:=f.axes e (T:=6144) (c:=12) (by omega) (by omega)
  apply grid u v (flat S) 2 4 0 2047 14 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases n:p.natDegree=13
 .obtain ⟨u,v⟩:=f.axes e (T:=6656) (c:=13) (by omega) (by omega)
  apply grid u v (flat S) 3 2 0 511 11 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases o:p.natDegree=14
 .obtain ⟨u,v⟩:=f.axes e (T:=7168) (c:=14) (by omega) (by omega)
  apply grid u v (flat S) 3 1 0 1023 7 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases q:p.natDegree=15
 .obtain ⟨u,v⟩:=f.axes e (T:=7680) (c:=15) (by omega) (by omega)
  apply grid u v (flat S) 3 1 0 511 7 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>omega
  .omega
  .decide
 omega
lemma pole70 (f:Frame S 512 4096 Hi Lo p)(d:0<S.e.natDegree)(M c n r:ℕ)(b:max S.e.natDegree p.natDegree<=c)(i:0<r)(h:r<=512)(a:28735+n*S.U.natDegree<(M+1)*r)(j:(7*c+64)*r<(n+1)*512):Cut S M:=by
 have g:(linear η high7).natDegree=4096:=udv η high7 12 (by decide) (by decide +kernel)
 exact Frame.uv6 η uASR f g d 7 63 c n r M
   (by decide) (by decide) b i h a (by omega)
lemma span70 (f:Frame S 512 4096 Hi Lo p)(x:2304<=S.U.natDegree)(w:S.U.natDegree<=7680):
  Cut S ((S.U.natDegree-(if S.U.natDegree<=3840 then 1370 else 1460))/2):=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top;have k:(if S.U.natDegree<=3840 then 1370 else 1460:ℕ)<=1460 /\ (3840<S.U.natDegree \/ (if S.U.natDegree<=3840 then 1370 else 1460:ℕ)=1370):=by split <;> omega
 by_cases a:0<S.e.natDegree
 .by_cases l:S.U.natDegree<=2304
  .exact pole70 η f a _ 4 90 506 (by omega) (by decide) (by decide) (by omega) (by decide)
  by_cases m:S.U.natDegree<=2816
  .exact pole70 η f a _ 5 99 512 (by omega) (by decide) (by decide) (by omega) (by decide)
  by_cases n:S.U.natDegree<=3840
  .exact pole70 η f a _ 7 113 512 (by omega) (by decide) (by decide) (by omega) (by decide)
  by_cases b:S.U.natDegree<=5888
  .exact pole70 η f a _ 11 141 512 (by omega) (by decide) (by decide) (by omega) (by decide)
  exact pole70 η f a _ 15 169 512 (by omega) (by decide) (by decide) (by omega) (by decide)
 have e:S.e.natDegree=0:=by omega
 by_cases o:p.natDegree=5
 .exact unL.relax (f.uAzf e (by omega)) (by omega)
 by_cases q:p.natDegree=6
 .exact unL.relax (u1Z.uBj6 η f e (by omega)) (by omega)
 by_cases r:p.natDegree=7
 .exact unL.relax (f.uAzg e (by omega)) (by omega)
 by_cases s:p.natDegree=8
 .exact unL.relax (uAsp η f e (by omega)) (by omega)
 by_cases v:p.natDegree=9
 .exact unL.relax (f.uCM1 e (by omega)) (by omega)
 by_cases c:p.natDegree=10
 .exact unL.relax (f.uCMw e (by omega)) (by omega)
 by_cases d:p.natDegree=11
 .exact unL.relax (f.uCMx e (by omega)) (by omega)
 by_cases g:p.natDegree=12
 .exact unL.relax (f.uCMy e (by omega)) (by omega)
 by_cases h:p.natDegree=13
 .exact unL.relax (f.uAg4 e (by omega)) (by omega)
 by_cases i:p.natDegree=14
 .exact unL.relax (f.uAg5 e (by omega)) (by omega)
 by_cases j:p.natDegree=15
 .exact unL.relax (f.uAg6 e (by omega)) (by omega)
 omega
end ut4
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
