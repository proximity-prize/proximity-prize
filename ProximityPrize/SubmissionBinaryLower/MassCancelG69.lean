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
private theorem plain (pk:ABj S a b c p) (e:S.e.natDegree=0) (en:S.e≠0):
  ABj S 0 0 c p:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 have zn:z≠0:=by intro hc;apply en;rw[<-hz,hc,map_zero]
 obtain ⟨W,dw,hw⟩:=pk
 refine ⟨C (C ((z^a)⁻¹*z^b))*W,(natDegree_C_mul_le _ _).trans dw,?_⟩
 intro R _ _ σ x y nil hJ hU he
 have v:=hw R σ x y nil hJ hU he
 rw[<-hz,eval₂_C] at v
 rw[pow_zero,one_mul,one_mul,map_mul,Ept,map_mul,map_pow,mul_assoc,<-v,
  <-map_pow,<-mul_assoc,<-map_mul,inv_mul_cancel₀ (pow_ne_zero _ zn),map_one,one_mul]
private theorem ApB (pk:ABj S 0 0 c p) {n:ℕ} (dn:p.natDegree=n) (pos:0<n):
  AXS S 0 0 c 0 n:=by
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at dn;omega
 exact ⟨⟨1,one_ne_zero,natDegree_one,by simpa using (ABj.const S 1).raise (Nat.zero_le c)⟩,
     ⟨p,pn,by omega,pk⟩⟩
private theorem trim {n:ℕ} (nz:q.coeff n≠0) (p:F[X]):
  ∃ z:F,(p+C z*q).coeff n=0:=by
 exact ⟨-p.coeff n/q.coeff n,by rw[coeff_add,coeff_C_mul,div_mul_cancel₀ _ nz,add_neg_cancel]⟩
private theorem BmW {n:ℕ} (dn:p.natDegree=n) (pos:0<n):p.coeff n≠0:=by
 subst n
 apply leadingCoeff_ne_zero.mpr
 intro z
 rw[z,natDegree_zero] at pos
 omega
private theorem DtZ (f:Frame S P D h l p) (e:S.e.natDegree=0)
  (sp:ATk h) {j:ℕ} (lo:p.natDegree<j) (ne:S.J.coeff j≠0):∃ k,j=2^k:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 rw[f.ej,<-hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt lo,add_zero] at ne
 exact sp j (by omega) (left_ne_zero_of_mul ne)
private theorem EOo (f:Frame S P D h l p) (e:S.e.natDegree=0)
  {i:ℕ} (pow:P=2^i) {j:ℕ} (lo:l.natDegree<j) (ne:S.U.coeff j≠0):P∣j:=by
 have lt:(l*S.e^S.ℓ).natDegree<j:=natDegree_mul_le.trans_lt (by rw[natDegree_pow,e];omega)
 rw[f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt lt,zero_add,f.len,pow] at ne
 obtain ⟨k,hk,_⟩:=uiL _ _ _ ne
 exact ⟨k,by rw[pow,hk,Nat.mul_comm]⟩
private theorem L7 (t:ℕ) (lo:5<=t) (hi:t<9):32<=2^t/\ 2^t<512:=
 ⟨Nat.pow_le_pow_right (by decide:0<2) lo,Nat.pow_lt_pow_right (by decide:1<2) hi⟩
private theorem K9 (k:ℕ) (hk:9<=k) (q:F[X]) (t:ℕ) (ht:5<=t) (tp:t<9):
 (q^(2^k)).coeff (2^t)=0:=by
 by_contra ne
 obtain ⟨r,hr,_⟩:=uiL _ _ _ ne
 have hl:=L7 t ht tp
 have hk':512<=2^k:=Nat.pow_le_pow_right (by decide:0<2) hk
 have h:r≠0:=by intro z;rw[z,zero_mul] at hr;omega
 have:=Nat.le_mul_of_pos_left (2^k) (Nat.pos_of_ne_zero h)
 omega
variable (η:BF64→+*F)
local notation "Hi" => linear η AG6
local notation "Lo" => linear η AHr
private def K2:List BF64:=[HE 9959144423440614003,HE 6308273566375083937,HE 6097963848548429257,HE 4358875223550155960]
private theorem Kj (f:Frame S 512 4096 Hi Lo p)
 (e:S.e.natDegree=0) (d:p.natDegree<=8):
 AUS η 5 K2 (S.J^2)≠0/\ AUS η 5 K2 S.J=0/\ AUS η 5 K2 S.U=0/\ AUS η 5 K2 (S.U^2)=0:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 have zn:z≠0:=by intro h;apply f.en;rw[<-hz,h,map_zero]
 have hh:AUS η 5 K2 (Hi^(2^1))=1:=by
  rw[ujc,ui0,show dot 5 K2 (shift 1 AG6)=1 by decide+kernel,map_one]
 have hj:AUS η 5 K2 Hi=0:=by
  rw[ui0,show dot 5 K2 AG6=0 by decide+kernel,map_zero]
 have hu:AUS η 5 K2 Lo=0:=by
  rw[ui0,show dot 5 K2 AHr=0 by decide+kernel,map_zero]
 have small (q:F[X]) (h:q.natDegree<2^5):AUS η 5 K2 q=0:=by
  rw[<-B4v η 5 K2]
  apply B88
  intro m hm _
  rw[coeff_eq_zero_of_natDegree_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hm)),coeff_zero]
 have away (k:ℕ) (hk:9<=k):AUS η 5 K2 (p^(2^k))=0:=by
  rw[<-B4v η 5 K2]
  apply B88
  intro m hm hm'
  change m<5+4 at hm'
  rw[K9 k hk p m (by omega) (by omega),coeff_zero]
 have js:S.J=C z*Hi+p:=by rw[f.ej,<-hz,mul_comm]
 have us:S.U=C (z^512)*Lo+p^(2^9):=by rw[f.eu,<-hz,f.len,map_pow,mul_comm Lo,show (2:ℕ)^9=512 by decide]
 refine ⟨?_,?_,?_,?_⟩
 .rw[js,show (2:ℕ)=2^1 by decide,add_pow_char_pow _ _ 2,mul_pow,<-map_pow,BSA,BQg,hh,
    small _ (by rw[natDegree_pow];omega),add_zero,mul_one]
  exact pow_ne_zero _ zn
 .rw[js,BSA,BQg,hj,small _ (by omega),mul_zero,add_zero]
 .rw[us,BSA,BQg,hu,away 9 le_rfl,mul_zero,add_zero]
 .have h2:AUS η 5 K2 (Lo^(2^1))=0:=by
   rw[ujc,ui0,show dot 5 K2 (shift 1 AHr)=0 by decide+kernel,map_zero]
  change AUS η 5 K2 (S.U^(2^1))=0
  rw[us,add_pow_char_pow _ _ 2,mul_pow,<-map_pow,<-pow_mul p,
   BSA,BQg,h2,show (2:ℕ)^9*2^1=2^10 by decide,away 10 (by decide),mul_zero,add_zero]
private def BtP:List BF64:=[HE 3227057134488530523,HE 6552194486264937417,HE 3691073527086031813]
private theorem L8 (f:Frame S 512 4096 Hi Lo p)
 (e:S.e.natDegree=0) (d:p.natDegree<=16):
 AUS η 6 BtP (S.J^2)≠0/\ AUS η 6 BtP S.J=0/\ AUS η 6 BtP S.U=0:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 have zn:z≠0:=by intro h;apply f.en;rw[<-hz,h,map_zero]
 have hh:AUS η 6 BtP (Hi^(2^1))=1:=by
  rw[ujc,ui0,show dot 6 BtP (shift 1 AG6)=1 by decide+kernel,map_one]
 have hj:AUS η 6 BtP Hi=0:=by
  rw[ui0,show dot 6 BtP AG6=0 by decide+kernel,map_zero]
 have hu:AUS η 6 BtP Lo=0:=by
  rw[ui0,show dot 6 BtP AHr=0 by decide+kernel,map_zero]
 have small (q:F[X]) (h:q.natDegree<2^6):AUS η 6 BtP q=0:=by
  rw[<-B4v η 6 BtP]
  apply B88
  intro m hm _
  rw[coeff_eq_zero_of_natDegree_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hm)),coeff_zero]
 have away (k:ℕ) (hk:9<=k):AUS η 6 BtP (p^(2^k))=0:=by
  rw[<-B4v η 6 BtP]
  apply B88
  intro m hm hm'
  change m<6+3 at hm'
  rw[K9 k hk p m (by omega) (by omega),coeff_zero]
 have js:S.J=C z*Hi+p:=by rw[f.ej,<-hz,mul_comm]
 have us:S.U=C (z^512)*Lo+p^(2^9):=by rw[f.eu,<-hz,f.len,map_pow,mul_comm Lo,show (2:ℕ)^9=512 by decide]
 refine ⟨?_,?_,?_⟩
 .rw[js,show (2:ℕ)=2^1 by decide,add_pow_char_pow _ _ 2,mul_pow,<-map_pow,BSA,BQg,hh,
    small _ (by rw[natDegree_pow];omega),add_zero,mul_one]
  exact pow_ne_zero _ zn
 .rw[js,BSA,BQg,hj,small _ (by omega),mul_zero,add_zero]
 .rw[us,BSA,BQg,hu,away 9 le_rfl,mul_zero,add_zero]
private def Lattice (q:F[X]):Prop:=∀ j,256<j ->q.coeff j≠0 ->512∣j
private theorem Lattice.mix (x:Lattice p) (y:Lattice q) (z:F):Lattice (p+C z*q):=by
 intro j lo nz
 by_cases e:p.coeff j=0
 .rw[coeff_add,coeff_C_mul,e,zero_add] at nz
  exact y _ lo (right_ne_zero_of_mul nz)
 exact x _ lo e
private theorem Lattice.BDs (x:Lattice p) {j:ℕ} (lo:512<j) (nz:(p^2).coeff j≠0):
  512∣j:=by
 obtain ⟨r,hr,nr⟩:=uiL p 1 j nz
 have:=x r (by omega) nr
 omega
private theorem K5 (f:Frame S 512 4096 Hi Lo p) (e:S.e.natDegree=0) (d:p.natDegree<=16):
 Lattice S.J/\ Lattice S.U:=by
 constructor
 .intro j lo nz
  obtain ⟨k,hk⟩:=DtZ f e (ueW η AG6) (by omega) nz
  have le:9<=k:=by
   by_contra! lt
   have h:2^k<=256:=Nat.pow_le_pow_right (by decide:0<2) (show k<=8 by omega)
   omega
  rw[hk]
  exact pow_dvd_pow (2:ℕ) le
 intro j lo nz
 have ld:(Lo).natDegree<=256:=ujC η _ 8 (by decide)
 exact EOo f e (i:=9) (by decide) (by omega) nz
private theorem K6 {i:ℕ} {v:List BF64} (y:AUS η i v p≠0):2^i<=p.natDegree:=by
 by_contra! KG
 apply y
 rw[<-B4v η i v]
 apply B88
 intro m hm _
 rw[coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le KG (Nat.pow_le_pow_right (by decide) ‹i<=m›)),coeff_zero]
private theorem K7 (pk:ABj S 0 0 c p) (pos:c<p.natDegree)
 (M:ℕ) (hi:p.natDegree+c<=M) (len:S.ℓ=512):Cut S M:=by
 apply oD (ApB pk rfl (by omega)) (flat S) (flat S) 1 0 0 c 1 _ (by decide) (by omega)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have l:i.val=0\/i.val=1:=by omega
  have r:i'.val=0\/i'.val=1:=by omega
  rcases l with l|l<;>rcases r with r|r<;>simp only [l,r,zero_mul,one_mul,add_zero] at eq<;>
   ext<;>dsimp only<;>omega
 .omega
 .omega
private theorem L5 (u:AXS S 0 512 0 (512*0) 4096) {n:ℕ} (v:AXS S 0 0 16 0 n)
 (len:S.ℓ=512) (lo:1024<n) (hi:n<4096) (dv:512∣n) (ne:n≠2048)
 :Cut S 1084:=by
 have K8:n=1536\/n=2560\/n=3072\/n=3584:=by omega
 rcases K8 with rfl|rfl|rfl|rfl
 .apply oD u v (flat S) 74 7 0 510 492 _ (by decide) (by rw[len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have eq1:8*i.val+3*j.val=8*i'.val+3*j'.val:=by omega
   ext<;>dsimp only<;>omega
  .decide
  .decide
 .apply oD u v (flat S) 76 7 0 509 505 _ (by decide) (by rw[len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have eq1:8*i.val+5*j.val=8*i'.val+5*j'.val:=by omega
   ext<;>dsimp only<;>omega
  .decide
  .decide
 .apply oD u v (flat S) 127 3 0 1020 489 _ (by decide) (by rw[len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have eq1:8*i.val+6*j.val=8*i'.val+6*j'.val:=by omega
   ext<;>dsimp only<;>omega
  .decide
  .decide
 .apply oD u v (flat S) 76 7 0 509 505 _ (by decide) (by rw[len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have eq1:8*i.val+7*j.val=8*i'.val+7*j'.val:=by omega
   ext<;>dsimp only<;>omega
  .decide
  .decide
private theorem L9 (u:AXS S 0 0 16 0 4096) {n:ℕ} (v:AXS S 0 0 32 0 n)
 (len:S.ℓ=512) (lo:2840<n) (hi:n<8192) (dv:512∣n)
 (no:n≠4096):Cut S 2872:=by
 have K8:n=3072\/n=3584\/n=4608\/n=5120\/n=5632\/n=6144\/n=6656\/n=7168\/n=7680:=by omega
 rcases K8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 .apply oD u v (flat S) 1 1 0 511 3 _ (by decide) (by rw[len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .decide
  .decide
 .apply oD u v (flat S) 1 1 0 511 3 _ (by decide) (by rw[len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .decide
  .decide
 .apply oD u v (flat S) 2 1 0 511 5 _ (by decide) (by rw[len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .decide
  .decide
 .apply oD u v (flat S) 2 1 0 511 5 _ (by decide) (by rw[len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .decide
  .decide
 .apply oD u v (flat S) 2 1 0 511 5 _ (by decide) (by rw[len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .decide
  .decide
 .apply oD u v (flat S) 2 2 0 1023 8 _ (by decide) (by rw[len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .decide
  .decide
 .apply oD u v (flat S) 4 2 0 511 11 _ (by decide) (by rw[len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .decide
  .decide
 .apply oD u v (flat S) 4 1 0 1023 9 _ (by decide) (by rw[len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .decide
  .decide
 .apply oD u v (flat S) 5 2 0 511 14 _ (by decide) (by rw[len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .decide
  .decide
private def K3 (p:F[X]):Prop:=∀ j,512<j ->p.coeff j≠0 ->512∣j
private theorem K3.mix (x:K3 p) (y:Lattice q) (z:F):K3 (p+C z*q):=by
 intro j lo nz
 by_cases e:p.coeff j=0
 .rw[coeff_add,coeff_C_mul,e,zero_add] at nz
  exact y _ (by omega) (right_ne_zero_of_mul nz)
 exact x _ lo e
private theorem K3.top (x:K3 p) (lo:512<p.natDegree):512∣p.natDegree:=
 x _ lo (BmW rfl (by omega))
private theorem Lattice.sq (x:Lattice p):K3 (p^2):=fun _ lo nz=>x.BDs lo nz
private theorem FlV {n:ℕ} (u:p.natDegree<=n) (v:q.natDegree<=n) (z:F):
 (p+C z*q).natDegree<=n:=natDegree_add_le _ _ |>.trans (max_le u ((natDegree_C_mul_le _ _).trans v))
private theorem Epu {n:ℕ} (u:p.natDegree<=n) (v:q.natDegree<=n) (pos:0<n)
 {z:F} (eq:(p+C z*q).coeff n=0):(p+C z*q).natDegree<n:=by
 have h:=FlV u v z
 exact lt_of_le_of_ne h (fun e=>BmW e pos eq)
private theorem L6 (f:Frame S 512 4096 Hi Lo p)
 (e:S.e.natDegree=0) (d:p.natDegree<=8)
 (ax:AXS S 0 512 0 (512*0) 4096) (K4:ABj S 0 0 8 S.J)
 (z:F) (pk:ABj S 0 0 8 (S.J+C z*S.U))
 (deg:(S.J+C z*S.U).natDegree=2048):Cut S 1084:=by
 let W:=S.J+C z*S.U
 have dw:W.natDegree=2048:=deg
 have dj:S.J.natDegree=4096:=by rw[f.jd,e]
 obtain ⟨a,ha⟩:=trim (BmW dj (by decide)) (W^2)
 obtain ⟨b,hb⟩:=trim (BmW dw (by decide)) (W^2+C a*S.J)
 let V:=W^2+C a*S.J+C b*W
 have vp:ABj S 0 0 16 V:=((pk.pow 2).add ((K4.scale a).raise (by decide))).add ((pk.scale b).raise (by decide))
 have vh:V.natDegree<4096:=by
  have s:(W^2).natDegree=4096:=by rw[natDegree_pow,dw]
  have h:=Epu s.le dj.le (by decide) ha
  exact FlV (show _<=4095 from Nat.le_of_lt_succ h) (show W.natDegree<=4095 by omega) b |>.trans_lt (by decide)
 obtain ⟨sq,dj0,du0,su⟩:=Kj η f e d
 have nw:AUS η 5 K2 W=0:=by rw[show W=S.J+C z*S.U from rfl,BSA,BQg,dj0,du0,mul_zero,zero_add]
 have nu:AUS η 5 K2 (W^2)≠0:=by
  unfold W
  change AUS η 5 K2 ((S.J+C z*S.U)^(2^1))≠0
  rw[add_pow_char_pow _ _ 2,mul_pow,<-map_pow,BSA,BQg,
   show (2:ℕ)^1=2 by decide,su,mul_zero,add_zero]
  exact sq
 have nv:AUS η 5 K2 V≠0:=by
  unfold V
  rw[BSA,BSA,BQg,BQg,dj0,nw,mul_zero,mul_zero,add_zero,add_zero]
  exact nu
 have vl:32<=V.natDegree:=K6 η nv
 obtain ⟨j,uy⟩:=K5 η f e (by omega)
 have wm:Lattice W:=j.mix uy z
 have vm:K3 V:=(wm.sq.mix j a).mix wm b
 by_cases low:V.natDegree<=1024
 .exact K7 vp (by omega) _ (by omega) f.len
 have dv:=vm.top (by omega)
 have ne:V.natDegree≠2048:=fun eq=>BmW eq (by decide) hb
 exact L5 ax (ApB vp rfl (by omega)) f.len
   (by omega) vh dv ne
theorem MwX (f:Frame S 512 4096 Hi Lo p)
 (e:S.e.natDegree=0) (dy:S.U.natDegree=4096):Cut S 1084:=by
 have dj:S.J.natDegree=4096:=by rw[f.jd,e]
 have d:p.natDegree<=8:=by have t:=f.top;omega
 obtain ⟨pack,_,pu,_⟩:=f.pack (c:=8) (by omega)
 have K4:=plain pack e f.en
 have ax:=(f.Ag5 e (T:=4096) (c:=8) (by omega) (by omega)).2
 obtain ⟨z,hz⟩:=trim (BmW dy (by decide)) S.J
 let W:=S.J+C z*S.U
 have pk:ABj S 0 0 8 W:=K4.add (((plain pu e f.en).scale z).raise (by decide))
 have wh:W.natDegree<4096:=Epu dj.le dy.le (by decide) hz
 obtain ⟨sq,_,_,su⟩:=Kj η f e d
 have nu:AUS η 5 K2 (W^2)≠0:=by
  change AUS η 5 K2 ((S.J+C z*S.U)^(2^1))≠0
  rw[add_pow_char_pow _ _ 2,mul_pow,<-map_pow,BSA,BQg,
   show (2:ℕ)^1=2 by decide,su,mul_zero,add_zero]
  exact sq
 have wl:32<=(W^2).natDegree:=K6 η nu
 rw[natDegree_pow] at wl
 by_cases low:W.natDegree<=1024
 .exact K7 pk (by omega) _ (by omega) f.len
 obtain ⟨j,uy⟩:=K5 η f e (by omega)
 have wm:Lattice W:=j.mix uy z
 have dv:512∣W.natDegree:=wm _ (by omega) (BmW rfl (by omega))
 by_cases eq:W.natDegree=2048
 .exact L6 η f e d ax K4 z pk eq
 exact L5 ax (ApB (pk.raise (show 8<=16 by decide)) rfl (by omega)) f.len
   (by omega) wh dv eq
theorem MwY (f:Frame S 512 4096 Hi Lo p)
 (e:S.e.natDegree=0) (dy:S.U.natDegree=8192):Cut S 2872:=by
 have dj:S.J.natDegree=4096:=by rw[f.jd,e]
 have d:p.natDegree<=16:=by have t:=f.top;omega
 obtain ⟨pack,_,pu,_⟩:=f.pack (c:=16) (by omega)
 have K4:=plain pack e f.en
 have ax:=ApB K4 dj (by decide)
 obtain ⟨z,hz⟩:=trim (BmW dy (by decide)) (S.J^2)
 obtain ⟨a,ha⟩:=trim (BmW dj (by decide)) (S.J^2+C z*S.U)
 let V:=S.J^2+C z*S.U+C a*S.J
 have pk:ABj S 0 0 32 V:=((K4.pow 2).add (((plain pu e f.en).scale z).raise (by decide))).add
  ((K4.scale a).raise (by decide))
 have vh:V.natDegree<8192:=by
  have s:(S.J^2).natDegree=8192:=by rw[natDegree_pow,dj]
  have h:=Epu s.le dy.le (by decide) hz
  exact FlV (show _<=8191 from Nat.le_of_lt_succ h) (show S.J.natDegree<=8191 by omega) a |>.trans_lt (by decide)
 obtain ⟨sq,dj0,du0⟩:=L8 η f e d
 have nv:AUS η 6 BtP V≠0:=by
  unfold V
  rw[BSA,BSA,BQg,BQg,dj0,du0,mul_zero,mul_zero,add_zero,add_zero]
  exact sq
 have vl:64<=V.natDegree:=K6 η nv
 by_cases low:V.natDegree<=2840
 .exact K7 pk (by omega) _ (by omega) f.len
 obtain ⟨j,uy⟩:=K5 η f e d
 have vm:K3 V:=(j.sq.mix uy z).mix j a
 have ne:V.natDegree≠4096:=fun eq=>BmW eq (by decide) ha
 exact L9 ax (ApB pk rfl (by omega)) f.len (by omega) vh (vm.top (by omega)) ne
private def IAo:uk4.CiG 6 3 AG6:=
 ⟨[HE 16521101737638755413,HE 2422357957737611825,HE 2990545450162614354],
  [HE 522772852359635064,HE 14325103950853898170,HE 11365852732186767204],by decide,by decide,by decide+kernel,by decide+kernel⟩
theorem BTl (f:Frame S 512 4096 Hi Lo p)
  (lo:1536<S.U.natDegree) (hi:S.U.natDegree<=8192):
  Cut S ((2*S.U.natDegree+400)/5):=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 by_cases ep:0<S.e.natDegree
 .have hd:(linear η AG6).natDegree=4096:=udv η AG6 12 (by decide) (by decide+kernel)
  exact Frame.uv6 η IAo f hd ep 7 63 16 176 512 _
   (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
 have e:S.e.natDegree=0:=by omega
 by_cases d4:p.natDegree=4
 .by_cases AUr:p.coeff 3=0
  .exact unL.B5W (utN.Hap η f e d4.le AUr) (by omega)
  exact unL.B5W (u1Z.A3T η f e d4 AUr) (by omega)
 by_cases d8:p.natDegree=8
 .exact unL.B5W (MwX η f e (by omega)) (by omega)
 by_cases d16:p.natDegree=16
 .exact unL.B5W (MwY η f e (by omega)) (by omega)
 by_cases d5:p.natDegree=5
 .obtain ⟨u,v⟩:=f.Ag5 e (T:=2560) (c:=5) (by omega) (by omega)
  apply oD u v (flat S) 3 6 0 511 27 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases d6:p.natDegree=6
 .obtain ⟨u,v⟩:=f.Ag5 e (T:=3072) (c:=6) (by omega) (by omega)
  apply oD u v (flat S) 6 3 0 1023 27 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases d7:p.natDegree=7
 .obtain ⟨u,v⟩:=f.Ag5 e (T:=3584) (c:=7) (by omega) (by omega)
  apply oD u v (flat S) 3 4 0 511 19 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases d9:p.natDegree=9
 .obtain ⟨u,v⟩:=f.Ag5 e (T:=4608) (c:=9) (by omega) (by omega)
  apply oD u v (flat S) 3 3 0 511 15 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases d10:p.natDegree=10
 .obtain ⟨u,v⟩:=f.Ag5 e (T:=5120) (c:=10) (by omega) (by omega)
  apply oD u v (flat S) 3 3 0 1023 15 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases d11:p.natDegree=11
 .obtain ⟨u,v⟩:=f.Ag5 e (T:=5632) (c:=11) (by omega) (by omega)
  apply oD u v (flat S) 3 2 0 511 11 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases d12:p.natDegree=12
 .obtain ⟨u,v⟩:=f.Ag5 e (T:=6144) (c:=12) (by omega) (by omega)
  apply oD u v (flat S) 2 4 0 2047 14 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases d13:p.natDegree=13
 .obtain ⟨u,v⟩:=f.Ag5 e (T:=6656) (c:=13) (by omega) (by omega)
  apply oD u v (flat S) 3 2 0 511 11 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases d14:p.natDegree=14
 .obtain ⟨u,v⟩:=f.Ag5 e (T:=7168) (c:=14) (by omega) (by omega)
  apply oD u v (flat S) 3 1 0 1023 7 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases d15:p.natDegree=15
 .obtain ⟨u,v⟩:=f.Ag5 e (T:=7680) (c:=15) (by omega) (by omega)
  apply oD u v (flat S) 3 1 0 511 7 _ (by decide) (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  .omega
  .decide
 omega
theorem CqK (f:Frame S 512 4096 Hi Lo p) (ep:0<S.e.natDegree)
  (M c n r:ℕ) (cc:max S.e.natDegree p.natDegree<=c) (rp:0<r) (rl:r<=512)
  (high:28735+n*S.U.natDegree<(M+1)*r) (size:(7*c+64)*r<(n+1)*512):Cut S M:=by
 have hd:(linear η AG6).natDegree=4096:=udv η AG6 12 (by decide) (by decide+kernel)
 exact Frame.uv6 η IAo f hd ep 7 63 c n r M
   (by decide) (by decide) cc rp rl high (by omega)
theorem O4P (f:Frame S 512 4096 Hi Lo p)
  (lo:2304<=S.U.natDegree) (hi:S.U.natDegree<=7680):
  Cut S ((S.U.natDegree-(if S.U.natDegree<=3840 then 1370 else 1460))/2):=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have tip:(if S.U.natDegree<=3840 then 1370 else 1460:ℕ)<=1460/\ (3840<S.U.natDegree \/(if S.U.natDegree<=3840 then 1370 else 1460:ℕ)=1370):=by split<;>omega
 by_cases ep:0<S.e.natDegree
 .by_cases c4:S.U.natDegree<=2304
  .exact CqK η f ep _ 4 90 506 (by omega) (by decide) (by decide) (by omega) (by decide)
  by_cases c5:S.U.natDegree<=2816
  .exact CqK η f ep _ 5 99 512 (by omega) (by decide) (by decide) (by omega) (by decide)
  by_cases c6:S.U.natDegree<=3840
  .exact CqK η f ep _ 7 113 512 (by omega) (by decide) (by decide) (by omega) (by decide)
  by_cases c11:S.U.natDegree<=5888
  .exact CqK η f ep _ 11 141 512 (by omega) (by decide) (by decide) (by omega) (by decide)
  exact CqK η f ep _ 15 169 512 (by omega) (by decide) (by decide) (by omega) (by decide)
 have e:S.e.natDegree=0:=by omega
 by_cases d5:p.natDegree=5
 .exact unL.B5W (f.uAzf e (by omega)) (by omega)
 by_cases d6:p.natDegree=6
 .exact unL.B5W (u1Z.Rrz η f e (by omega)) (by omega)
 by_cases d7:p.natDegree=7
 .exact unL.B5W (f.uAzg e (by omega)) (by omega)
 by_cases d8:p.natDegree=8
 .exact unL.B5W (MwX η f e (by omega)) (by omega)
 by_cases d9:p.natDegree=9
 .exact unL.B5W (f.uCM1 e (by omega)) (by omega)
 by_cases d10:p.natDegree=10
 .exact unL.B5W (f.uCMw e (by omega)) (by omega)
 by_cases d11:p.natDegree=11
 .exact unL.B5W (f.uCMx e (by omega)) (by omega)
 by_cases d12:p.natDegree=12
 .exact unL.B5W (f.uCMy e (by omega)) (by omega)
 by_cases d13:p.natDegree=13
 .exact unL.B5W (f.uAg4 e (by omega)) (by omega)
 by_cases d14:p.natDegree=14
 .exact unL.B5W (f.uAg5 e (by omega)) (by omega)
 by_cases d15:p.natDegree=15
 .exact unL.B5W (f.uAg6 e (by omega)) (by omega)
 omega
end ut4
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
