import ProximityPrize.SubmissionBinaryLower.JGrid53
import ProximityPrize.SubmissionBinaryLower.Beta9bOne69
set_option Elab.async false
set_option linter.all false
section UnitJMass52
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
namespace ukN
variable {F:Type} [Field F]
section
def base52:List BF64:=[elt 0xc82075be007ffdae,elt 0x415ef51567df0905,elt 0x9651ede8ca84bc28,elt 0xadc35617ac21fd8d,elt 0x5a33b8dde01ea7b5,elt 0x2be76cb4474c4df3,elt 0x70878191d39820e1]
def top52:List BF64:=[elt 0x4a41ee7999c7f0bb,elt 0x778affbe3d66a96f,elt 0xc5eba22f5f53ce05,elt 0xaa11931116bbc1cf,elt 0x8d4f38e66dc75d6c,elt 0xf942708d93b9639f,elt 0xf60399a4dd9e6971,elt 1]
lemma split (η:BF64 →+* F) [CharP F 2]:
  linear η high5=linear η base52+(linear η top52)^128:=by
 have h:high5=plus base52 (shift 7 top52):=by decide +kernel
 rw[show (128:ℕ)=2^7 by decide,ujc,h]
 unfold linear;rw[lplus]
def BitForm (f:F[X]):Prop:=Sparse f/\f.natDegree<=128
private lemma bits {f:F[X]}(d:BitForm f) {n:ℕ}(c:f.coeff n≠0):
  n<=8\/n=16\/n=32\/n=64\/n=128:=by
 by_cases h:n<=8
 .exact .inl h
 have e: n<=128:=(le_natDegree_of_ne_zero c).trans d.2;obtain ⟨i,rfl⟩:=d.1 n (by omega) c
 have a:4<= i:=by
  by_contra! t
  have w:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show i<=3 by omega)
  omega
 have b:i<=7:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp e
 interval_cases i<;>decide
private lemma factor {p q:F[X]} {m:ℕ}(h:(p*q).coeff m≠0):
  ∃ i j:ℕ,i+j=m/\p.coeff i≠0/\q.coeff j≠0:=by
 rw[coeff_mul] at h;obtain ⟨⟨i,j⟩,mem,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero h;exact ⟨i,j,Finset.mem_antidiagonal.mp mem,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
private lemma pair {p q:F[X]}(b:BitForm p)(c:BitForm q)(i j:ℕ)(e:i=16/\j=32\/i=16/\j=64\/i=32/\j=64):
  (p*q).coeff (i+j)=p.coeff i*q.coeff j+p.coeff j*q.coeff i:=by
 let s:Finset (ℕ×ℕ):={(i,j),(j,i)}
 have a:s⊆Finset.antidiagonal (i+j):=by
  intro z mem;simp only[s,Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>dsimp only;omega
 rw[coeff_mul,<-Finset.sum_subset a]
 .simp[s,show i≠j by omega]
 rintro ⟨u,v⟩ mem outside;have d:u+v=i+j:=Finset.mem_antidiagonal.mp mem;simp only[s,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have:=bits b (left_ne_zero_of_mul ne:p.coeff u≠0);have:=bits c (right_ne_zero_of_mul ne:q.coeff v≠0)
 lia
private lemma triple {p q r:F[X]}(d:BitForm p)(f:BitForm q)(h:BitForm r):
  (p*q*r).coeff 112=
   (p.coeff 16*q.coeff 32+p.coeff 32*q.coeff 16)*r.coeff 64+
   ((p.coeff 16*q.coeff 64+p.coeff 64*q.coeff 16)*r.coeff 32+
   (p.coeff 32*q.coeff 64+p.coeff 64*q.coeff 32)*r.coeff 16):=by
 let s:Finset (ℕ×ℕ):={(48,64),(80,32),(96,16)}
 have g:s⊆Finset.antidiagonal 112:=by
  intro z mem;simp only[s,Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset g]
 .have a:(p*q).coeff 48=_:=pair d f 16 32 (by decide)
  have b:(p*q).coeff 80=_:=pair d f 16 64 (by decide)
  have c:(p*q).coeff 96=_:=pair d f 32 64 (by decide)
  simp[s,a,b,c]
 rintro ⟨u,v⟩ mem outside;have n:u+v=112:=Finset.mem_antidiagonal.mp mem;simp only[s,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 obtain ⟨i,j,e,hi,hj⟩:=factor (left_ne_zero_of_mul ne:(p*q).coeff u≠0);have k:=bits d hi;have l:=bits f hj;have m:=bits h (right_ne_zero_of_mul ne:r.coeff v≠0);omega
lemma topBits [CharP F 2](η:BF64 →+* F):BitForm (linear η top52):=
 ⟨ueW η _,ujC η _ 7 (by decide)⟩
lemma baseBits [CharP F 2](η:BF64 →+* F):BitForm (linear η base52):=
 ⟨ueW η _,ujC η _ 7 (by decide)⟩
lemma lowBits [CharP F 2](η:BF64 →+* F):BitForm (linear η low5):=
 ⟨ueW η _,ujC η _ 7 (by decide)⟩
private def minor (a b c:List BF64):BF64:=
 (atIndex a 4*atIndex b 5+atIndex a 5*atIndex b 4)*atIndex c 6+
 ((atIndex a 4*atIndex b 6+atIndex a 6*atIndex b 4)*atIndex c 5+
  (atIndex a 5*atIndex b 6+atIndex a 6*atIndex b 5)*atIndex c 4)
lemma nonzero [CharP F 2](η:BF64 →+* F):
  (linear η top52*linear η base52*linear η low5).coeff 112≠0:=by
 rw[triple (topBits η) (baseBits η) (lowBits η),
  show (16:ℕ)=2^4 by decide,show (32:ℕ)=2^5 by decide,show (64:ℕ)=2^6 by decide]
 simp only[uek,<-map_mul,<-map_add];exact (map_ne_zero η).mpr (show minor top52 base52 low5≠0 by unfold minor;simp only[<- FastBF64.fastMul_eq];decide +kernel)
variable [CharP F 2]
private lemma tiny {a b:F[X]}(c:a.natDegree<=4) {j:ℕ}(d:(a*b^128).coeff j≠0):∃ k:ℕ,128*k<=j/\j<=128*k+4:=by
 obtain ⟨u,v,e,hu,hv⟩:=factor d;obtain ⟨k,hk,_⟩:=uiL b 7 v hv;have h: u<=4:=(le_natDegree_of_ne_zero hu).trans c;refine ⟨k,?_⟩;norm_num at hk;omega
private lemma zeroPair {a p q:F[X]}(c:a.natDegree<=4)(d:BitForm p)(f:BitForm q)(b:F[X])(n:ℕ)(r:n<=4):
  (a*b^128*(p*q)).coeff (129*n+112)=0:=by
 by_contra nz
 obtain ⟨j,k,e,hj,hk⟩:=factor nz;obtain ⟨i,lo,hi⟩:=tiny c hj;obtain ⟨x,y,hxy,hx,hy⟩:=factor hk;have o:=bits d hx;have h:=bits f hy;have l:i<=n:=by omega
 have m:x+y<=256:=by omega
 have g:i=n\/i+1=n:=by omega
 rcases g with rfl|rfl<;>omega
private lemma liveTriple {a p q r:F[X]}(d:a.natDegree<=4)(b:a≠0)(f:BitForm p)(g:BitForm q)(l:BitForm r)(m:(p*q*r).coeff 112≠0):
  (a*a^128*(p*q*r)).coeff (129*a.natDegree+112)≠0:=by
 have c:(a*a^128).natDegree=129*a.natDegree:=by
  rw[natDegree_mul b (pow_ne_zero _ b),natDegree_pow];omega
 rw[coeff_mul,Finset.sum_eq_single (129*a.natDegree,112)]
 .exact mul_ne_zero (show (a*a^128).coeff (129*a.natDegree)≠0 by rw[<-c];exact leadingCoeff_ne_zero.mpr (mul_ne_zero b (pow_ne_zero _ b))) m
 .rintro ⟨j,k⟩ mem outside
  have e:j+k=129*a.natDegree+112:=Finset.mem_antidiagonal.mp mem
  by_contra h
  obtain ⟨i,lo,hi⟩:=tiny d (left_ne_zero_of_mul h:(a*a^128).coeff j≠0);obtain ⟨u,v,huv,hu,hv⟩:=factor (right_ne_zero_of_mul h:(p*q*r).coeff k≠0);obtain ⟨x,y,hxy,hx,hy⟩:=factor hu;have w:=bits f hx;have n:=bits g hy;have t:=bits l hv;have o:i<=a.natDegree:=by omega
  have s:x+y+v<=384:=by omega
  have li:i=a.natDegree\/i+1=a.natDegree\/i+2=a.natDegree:=by omega
  apply outside;rw[Prod.mk.injEq];rcases li with hi|hi|hi<;>omega
 .intro h
  exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
lemma incompatible {a b c d p q r:F[X]}(g:a.natDegree<=4)(m:b.natDegree<=4)(k:c.natDegree<=4)(o:d.natDegree<=4)(s:a≠0)(i:BitForm p)(l:BitForm q)(j:BitForm r)(v:(p*q*r).coeff 112≠0)(t:((a*p+c)*q+(b*p+d))*(a^128*r+b^128)=(a*p+c)*(c^128*r+d^128)):False:=by
 have h:BitForm (1:F[X]):=by
  refine ⟨?_,by simp⟩
  intro n pos hn;exact False.elim (hn (coeff_eq_zero_of_natDegree_lt (by simpa using pos)))
 have e:a*a^128*(p*q*r)+a*b^128*(p*q)+c*a^128*(q*r)+c*b^128*(q*1)+
   b*a^128*(p*r)+b*b^128*(p*1)+d*a^128*(r*1)+d*b^128*(1*1)=
   a*c^128*(p*r)+a*d^128*(p*1)+c*c^128*(r*1)+c*d^128*(1*1):=by
  linear_combination t
 have z:=congrArg (fun f:F[X]=>f.coeff (129*a.natDegree+112)) e
 simp only[coeff_add,zeroPair g i l b _ g,zeroPair k l j a _ g,
  zeroPair k l h b _ g,zeroPair m i j a _ g,zeroPair m i h b _ g,
  zeroPair o j h a _ g,zeroPair o h h b _ g,zeroPair g i j c _ g,
  zeroPair g i h d _ g,zeroPair k j h c _ g,zeroPair k h h d _ g,add_zero] at z
 exact liveTriple g s i l j v z
lemma uCOB {b c d p q r:F[X]}(a:b.natDegree<=4)(i:c.natDegree<=4)(l:d.natDegree<=4)(j:b≠0)(m:BitForm p)(g:BitForm q)(h:BitForm r)(n:(p*q*r).coeff 112≠0)(t:q.natDegree<=64)(v:r.natDegree<=64)(k:(c*q+(b*p+d))*b^128=c*(c^128*r+d^128)):False:=by
 have o:BitForm (q^2):=⟨g.1.twist 1,by rw[natDegree_pow];omega⟩
 have s:BitForm (r^2):=⟨h.1.twist 1,by rw[natDegree_pow];omega⟩
 have e:b*b^128*(p*q*r)+c*b^128*(q^2*r)+d*b^128*(q*r)=
   c*c^128*(q*r^2)+c*d^128*(q*r):=by
  linear_combination q*r*k
 have z:=congrArg (fun f:F[X]=>f.coeff (129*b.natDegree+112)) e
 simp only[coeff_add,zeroPair i o h b _ a,zeroPair l g h b _ a,
  zeroPair i g s c _ a,zeroPair i g h d _ a,add_zero] at z
 exact liveTriple a j m g h n z
end
section
open uoI
variable [CharP F 2]
private lemma filterMul (i:ℕ)(p q:F[X]):
  residue 128 i (p*q^128)=residue 128 i p*q^128:=by
 ext n;rw[coeff_residue,coeff_mul,coeff_mul];split_ifs with h
 .apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem;have a:u+v=n:=Finset.mem_antidiagonal.mp mem;dsimp only
  by_cases z:(q^128).coeff v=0
  .rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 7 v z;norm_num at hk;rw[coeff_residue,ite_eq_left (show u%128=i by omega)]
 symm
 apply Finset.sum_eq_zero;rintro ⟨u,v⟩ mem;have a:u+v=n:=Finset.mem_antidiagonal.mp mem;dsimp only
 by_cases z:(q^128).coeff v=0
 .rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 7 v z;norm_num at hk;rw[coeff_residue,ite_eq_right (show u%128≠i by omega),zero_mul]
private lemma rootAux [PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp;obtain ⟨b,eb⟩:=hq;exact ⟨a+b,by rw[residue_add,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases e:n%128=i
  .have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    .subst j;simp[coeff_residue,e]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c;have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7;refine ⟨C z*Polynomial.X^(n/128),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/128*128=n by omega]
  refine ⟨0,?_⟩;rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  .subst j;simp[coeff_residue,e]
  simp[coeff_residue,coeff_monomial,k]
private lemma root [PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128/\128*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p;refine ⟨q,e,?_⟩
 by_cases a:q=0
 .simp[a]
 have bound:(residue 128 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj;simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ a),
  natDegree_X_pow,natDegree_pow] at bound
 omega
private lemma stratum {A B W p h a b w:F[X]} {i:ℕ}(_dA:A.natDegree<=600)(n:B.natDegree<=600)(o:W.natDegree<=2048)(c:h.natDegree=128)(e:A*h^128+B=W*p^128)(g:residue 128 i A=Polynomial.X^i*a^128)(j:residue 128 i B=Polynomial.X^i*b^128)(k:residue 128 i W=Polynomial.X^i*w^128)(db:128*b.natDegree<=B.natDegree)(q:128*w.natDegree<=W.natDegree):
  a*h+b=w*p/\w^128*A=W*a^128/\w^128*B=W*b^128:=by
 have d:=congrArg (residue 128 i) e;rw[residue_add,filterMul,filterMul,g,j,k,mul_assoc,mul_assoc,<-mul_add] at d;have s:=mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R:=F))) d
 have r:a*h+b=w*p:=by
  have l:(a*h+b)^(2^7)=(w*p)^(2^7):=by
   rw[add_pow_char_pow _ _ 2,mul_pow,mul_pow];exact s
  have z:(a*h+b-w*p)^(2^7)=0:=by rw[sub_pow_char_pow _ _ 7,l,sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)
 have id:(w^128*A-W*a^128)*h^128=W*b^128-w^128*B:=by
  linear_combination w^128*e-W*s
 have t:w^128*A=W*a^128:=by
  by_contra hn
  have f:h≠0:=by intro zz;rw[zz,natDegree_zero] at c;omega
  have top:16384<=((w^128*A-W*a^128)*h^128).natDegree:=by
   rw[natDegree_mul (sub_ne_zero.mpr hn) (pow_ne_zero _ f),natDegree_pow,c];omega
  rw[id] at top
  have m: (W*b^128-w^128*B).natDegree<=2648:=by
   apply (natDegree_sub_le _ _).trans;apply max_le
   .apply natDegree_mul_le.trans
    rw[natDegree_pow];omega
   apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  omega
 rw[t,sub_self,zero_mul] at id;exact ⟨r,t,(sub_eq_zero.mp id.symm).symm⟩
private lemma obstruction [PerfectRing F 2]
  {A B C₀ D W p e y h l:F[X]}(x:A.natDegree<=600)(dB:B.natDegree<=600)(dC:C₀.natDegree<=600)(dD:D.natDegree<=600)(j:W.natDegree<=2048)(k:h.natDegree=128)(an:A≠0\/B≠0)(wn:W≠0)(s:A*h^128+C₀=W*e^128)(t:B*h^128+D=W*p^128)(v:(e*y+p)*(A*l+B)=e*(C₀*l+D))(sh:BitForm h)(q:BitForm y)(o:BitForm l)(n:(h*y*l).coeff 112≠0)(dy:y.natDegree<=64)(dl:l.natDegree<=64):False:=by
 let T:=if A=0 then B else A;have tn:T≠0:=by unfold T;split<;>tauto
 let i:=T.natDegree%128;obtain ⟨a,ea,da⟩:=root i A;obtain ⟨b,eb,db⟩:=root i B;obtain ⟨c,ec,dc⟩:=root i C₀;obtain ⟨d,ed,dd⟩:=root i D;obtain ⟨w,ew,dw⟩:=root i W
 have r:a≠0\/b≠0:=by
  by_contra! z
  have top:T.coeff T.natDegree≠0:=leadingCoeff_ne_zero.mpr tn
  have m: (residue 128 i T).coeff T.natDegree=T.coeff T.natDegree:=by
   rw[coeff_residue,ite_eq_left rfl]
  have tr:residue 128 i T=0:=by
   unfold T
   split
   .rw[eb,z.2,zero_pow (by decide:(128:ℕ)≠0),mul_zero]
   rw[ea,z.1,zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  rw[tr,coeff_zero] at m;exact top m.symm
 obtain ⟨x₁,x₂,x₃⟩:=stratum x dC j k s ea ec ew dc dw;obtain ⟨y₁,y₂,y₃⟩:=stratum dB dD j k t eb ed ew dd dw
 have f:((a*h+c)*y+(b*h+d))*(a^128*l+b^128)=(a*h+c)*(c^128*l+d^128):=by
  rw[x₁,y₁];apply mul_left_cancel₀ wn;linear_combination w*w^128*v-w*(e*y+p)*l*x₂-w*(e*y+p)*y₂+w*e*l*x₃+w*e*y₃
 by_cases g:a=0
 .simp only[g,zero_pow (by decide:(128:ℕ)≠0),zero_mul,zero_add] at f
  exact uCOB (b:=b) (c:=c) (d:=d) (by omega) (by omega) (by omega)
   (r.resolve_left (not_not.mpr g)) sh q o n dy dl f
 exact incompatible (a:=a) (b:=b) (c:=c) (d:=d) (by omega) (by omega) (by omega)
  (by omega) g sh q o n f
lemma projected [PerfectRing F 2](η:BF64 →+* F)
  {A B C₀ D W p e U:F[X]}(g:A.natDegree<=435)(q:B.natDegree<=435)(r:C₀.natDegree<=435)(s:D.natDegree<=435)(j:15808<=U.natDegree)(d:W≠0)(c:A*linear η high5+C₀=W*e^128)(a:B*linear η high5+D=W*U)(i:U=linear η low5*e^128+p^128)(n:p*B=e*D):False:=by
 have t:W.natDegree<=2048:=by
  have un:U≠0:=by intro f;rw[f,natDegree_zero] at j;omega
  have b:(B*linear η high5+D).natDegree<=435+16384:=by
   apply (natDegree_add_le _ _).trans
   exact max_le (natDegree_mul_le.trans (Nat.add_le_add q (ujC η high5 14
    (by decide)))) (by omega)
  rw[a,natDegree_mul d un] at b;omega
 let y:=linear η base52;let h:=linear η top52;let l:=linear η low5;have dy:y.natDegree<=64:=ujC η base52 6 (by decide)
 have v:h.natDegree=128:=udv η top52 7 (by decide) (by decide +kernel)
 have b:l.natDegree<=64:=ujC η low5 6 (by decide)
 have k:(B-A*l).natDegree<=499:=(natDegree_sub_le _ _).trans (max_le (by omega)
  (natDegree_mul_le.trans (Nat.add_le_add g b)))
 have w:(C₀+A*y).natDegree<=499:=(natDegree_add_le _ _).trans (max_le (by omega)
  (natDegree_mul_le.trans (Nat.add_le_add g dy)))
 have m:(D-C₀*l+(B-A*l)*y).natDegree<=600:=by
  apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_sub_le _ _).trans (max_le (by omega) ?_)) ?_
  .exact natDegree_mul_le.trans ((Nat.add_le_add r b).trans (by decide))
  exact natDegree_mul_le.trans ((Nat.add_le_add k dy).trans (by decide))
 have an:A≠0\/B-A*l≠0:=by
  by_contra! z
  have un:U≠0:=by intro f;rw[f,natDegree_zero] at j;omega
  have o:B=0:=by simpa [z.1] using z.2
  rw[o,zero_mul,zero_add] at a;rw[a,natDegree_mul d un] at s;omega
 rw[split η] at c a;change A*(y+h^128)+C₀=W*e^128 at c;change B*(y+h^128)+D=W*U at a;change U=l*e^128+p^128 at i;rw[i] at a
 apply obstruction (A:=A) (B:=B-A*l) (C₀:=C₀+A*y) (D:=D-C₀*l+(B-A*l)*y)
  (e:=e) (p:=p) (by omega) (by omega) (by omega) m t v an d
  _ _ _ (topBits η) (baseBits η) (lowBits η) (nonzero η) dy b
 .linear_combination c
 .linear_combination a-l*c
 linear_combination n
end
section
variable {S:Source F} {p:F[X]}(η:BF64 →+* F)
local notation "Hi" => linear η high5
local notation "Lo" => linear η low5
attribute [local irreducible] linear
private lemma packed (f:Frame S 128 16384 Hi Lo p)(a:S.e.natDegree<=145)(b:p.natDegree<=145):
  Packed S 1 0 145 Hi/\Packed S 1 0 145 1:=by
 constructor
 .refine ⟨here S.e*C Hi-here p,?_,?_⟩
  .apply (natDegree_sub_le _ _).trans
   refine max_le (natDegree_mul_le.trans ?_) ((here_deg _).trans b);rw[natDegree_C,add_zero];exact (here_deg _).trans a
  intro R _ _ σ x y nil hJ hU he;rw[f.ej,eval₂_add,eval₂_mul] at hJ;rw[map_sub,map_mul,see_here,see_here,see_eval,pow_zero,one_mul,pow_one];change S.e.eval₂ σ x*(Hi).eval₂ σ (x+y)=_;rw[f.high R σ x y];linear_combination hJ
 refine ⟨here S.e,(here_deg _).trans a,?_⟩;intro R _ _ σ x y nil hJ hU he;rw[map_one,mul_one,pow_one,pow_zero,one_mul,see_here]
private lemma mix [CharP F 2](f:Frame S 128 16384 Hi Lo p)(d:S.e.natDegree<=145)(g:p.natDegree<=145)(no: ¬ Cut S ((16819+S.U.natDegree)/3)) {B D W:F[X]}(b:B.natDegree<=435)(c:D.natDegree<=435)(a:B*Hi+D=W*S.U):p*B=S.e*D:=by
 by_contra n
 apply no;refine ⟨1,by decide,p*B-S.e*D,sub_ne_zero.mpr n,?_,?_⟩
 .apply (natDegree_sub_le _ _).trans_lt
  apply max_lt
  .exact natDegree_mul_le.trans_lt ((Nat.add_le_add g b).trans_lt (by omega))
  exact natDegree_mul_le.trans_lt ((Nat.add_le_add d c).trans_lt (by omega))
 intro R _ _ σ x y nil hJ hU he;rw[pow_one] at nil;have z:p*B-S.e*D=S.J*B-S.e*W*S.U:=by rw[f.ej];linear_combination -S.e*a
 rw[nil,add_zero,z,map_sub,map_mul,map_mul];have i:(eval₂RingHom σ x) S.J=0:=hJ;have h:(eval₂RingHom σ x) S.U=0:=hU;rw[i,h,zero_mul,mul_zero,sub_zero]
variable [CharP F 2] [PerfectRing F 2]
private lemma narrow (f:Frame S 128 16384 Hi Lo p)(x:15808<=S.U.natDegree)(w:S.e.natDegree<=145)(v:p.natDegree<=145)(no: ¬ Cut S ((16819+S.U.natDegree)/3)) {A B C₀ D:F[X]}(s:A.natDegree<=435)(l:B.natDegree<=435)(m:C₀.natDegree<=435)(i:D.natDegree<=435)(n:(A*Hi+C₀)*S.U=(B*Hi+D)*S.e^S.ℓ):A=0/\B=0/\C₀=0/\D=0:=by
 have ex:S.e^S.ℓ∣A*Hi+C₀:=f.redU.symm.dvd_of_dvd_mul_right ⟨B*Hi+D,by rw[n,mul_comm]⟩
 obtain ⟨W,hw⟩:=ex;rw[mul_comm (S.e^S.ℓ)] at hw
 have h:B*Hi+D=W*S.U:=by
  apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en);rw[<-n,hw];ring
 have j:(Hi).natDegree=16384:=udv η high5 14 uhw.1 uhw.2;have o:Hi≠0:=by intro z;rw[z,natDegree_zero] at j;omega
 by_cases q:W=0
 .have k (a c:F[X]) (dc:c.natDegree<=435) (he:a*Hi+c=0):a=0/\c=0:=by
   by_cases g:a=0
   .exact ⟨g,by simpa [g] using he⟩
   have t:c.natDegree<(a*Hi).natDegree:=by rw[natDegree_mul g o,j];omega
   have r:=(natDegree_add_eq_left_of_natDegree_lt t);rw[he,natDegree_zero,natDegree_mul g o,j] at r;omega
  rw[q,zero_mul] at hw h;obtain ⟨a,c⟩:=k A C₀ m hw;obtain ⟨b,d⟩:=k B D i h;exact ⟨a,b,c,d⟩
 rw[f.len] at hw
 exact False.elim (projected η s l m i x q hw h
  (by rw[f.eu,f.len]) (mix η f w v no l i h))
private lemma independent (f:Frame S 128 16384 Hi Lo p)(o:15808<=S.U.natDegree)(m:S.e.natDegree<=145)(k:p.natDegree<=145)(no: ¬ Cut S ((16819+S.U.natDegree)/3))(w:Bool × Bool × Fin (435+1) -> F)(n:w≠0):
  (∑ i,C (w i)*square Hi 1 S.U (S.e^S.ℓ) 435 i)≠0:=by
 let r (i j:Bool):=row (fun t=>w (i,j,t))
 let g (i:Bool):=∑ j,pick S.U (S.e^S.ℓ) j*r i j
 have l:(∑ i,C (w i)*square Hi 1 S.U (S.e^S.ℓ) 435 i)=∑ i,pick Hi 1 i*g i:=by
  rw[Fintype.sum_prod_type];apply Finset.sum_congr rfl;intro i _;unfold g;rw[Fintype.sum_prod_type,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;unfold r row;rw[Finset.mul_sum,Finset.mul_sum];apply Finset.sum_congr rfl;intro t _;unfold square;ring
 rw[l];intro z;simp only[g,Fintype.sum_bool,pick,ite_true,Bool.false_eq_true,ite_false] at z;have h (i j:Bool):(r i j).natDegree<=435:=row_deg _
 obtain ⟨a,b,c,d⟩:=narrow η f o m k no (h true true)
  (show (-(r true false)).natDegree<=435 by rw[natDegree_neg];exact h _ _)
  (h false true)
  (show (-(r false false)).natDegree<=435 by rw[natDegree_neg];exact h _ _)
  (by linear_combination z)
 have q:∀ i j,r i j=0:=by
  rintro (_|_) (_|_)
  .exact neg_eq_zero.mp d
  .exact c
  .exact neg_eq_zero.mp b
  exact a
 apply n;funext ⟨i,j,t⟩;exact row_zero _ (q i j) t
lemma u8E (f:Frame S 128 16384 Hi Lo p)(k:15808<=S.U.natDegree)(j:S.U.natDegree<=18560):Cut S ((16819+S.U.natDegree)/3):=by
 have t:=f.top;have c:S.e.natDegree<=145:=by omega
 have d:p.natDegree<=145:=by omega
 obtain ⟨ph,po⟩:=packed η f c d;have h:(Hi).natDegree=16384:=udv η high5 14 uhw.1 uhw.2
 by_contra no
 obtain ⟨_,_,pu,pe⟩:=f.pack le_rfl;let P:=square Hi 1 S.U (S.e^S.ℓ) 435
 have i (z):Packed S 1 S.ℓ (145+435) (P z):=by
  have a:Packed S 1 0 145 (pick Hi 1 z.1):=by unfold pick;split;exact ph;exact po
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pe
  simpa [P,square] using ((a.mul b).shift z.2.2.val).raise
   (show 145+0+z.2.2.val<=145+435 by omega)
 have top (z):(P z).natDegree<=16384+S.U.natDegree+435:=by
  apply natDegree_mul_le.trans;apply Nat.add_le_add
  .apply natDegree_mul_le.trans
   apply Nat.add_le_add
   .unfold pick
    split
    .exact h.le
    simp
   unfold pick
   split
   .exact le_rfl
   rw[natDegree_pow,f.len];omega
  rw[natDegree_X_pow];omega
 have g:(145+435+1)*3<Fintype.card (Bool × Bool × Fin (435+1)):=by
  simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];decide
 obtain ⟨q,hq,dq,cut⟩:=interpolateWith S P 1 S.ℓ (145+435) 3 _ i top
  (independent η f (by omega) c d no) (by rw[f.len];decide) g
 exact no ⟨3,by decide,q,hq,by omega,cut⟩
end
end ukN
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}(η:BF64 →+* F)
private def vec8:List BF64:=[elt 0x770f4fdaf13f1456,elt 0xc516015e772d64b6,elt 0x549360d363e517d,elt 0xd03f0b31c6217456]
private lemma hi8:readVec η 6 vec8 (linear η high8)=1:=by rw[ui0,show dot 6 vec8 high8=1 by decide +kernel,map_one]
private lemma lo8_0:readVec η 6 vec8 ((linear η low8)^(2^0))=0:=by rw[ujc,ui0,show dot 6 vec8 (shift 0 low8)=0 by decide +kernel,map_zero]
private lemma lo8_1:readVec η 6 vec8 ((linear η low8)^(2^1))=0:=by rw[ujc,ui0,show dot 6 vec8 (shift 1 low8)=0 by decide +kernel,map_zero]
private def vec9:List BF64:=[elt 0xb2fb509f52a72d4c,elt 0x85f32030579ceb87]
private lemma hi9:readVec η 6 vec9 (linear η high9)=1:=by rw[ui0,show dot 6 vec9 high9=1 by decide +kernel,map_one]
private lemma lo9_0:readVec η 6 vec9 ((linear η low9)^(2^0))=0:=by rw[ujc,ui0,show dot 6 vec9 (shift 0 low9)=0 by decide +kernel,map_zero]
private lemma uBUY (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  {d c:ℕ}(j:S.e.natDegree=d)(i:d+max d p.natDegree<= c)(n:p.natDegree<64)(dt:S.U.natDegree=1024*S.e.natDegree+1024):
  ∃ V:ℕ,64<= V/\V<=512/\Axis S 1 (2*1024) c (d+2*(1024*d)) V:=by
 have k:(linear η high8).natDegree<=2048:=ujC η high8 11 (by decide)
 have h:=f.start (ueW η high8) k (hi8 η) 2
 have g:=f.reduce (ueW η low8) dt 1 (by decide)
  (lo8_1 η) 1024 h (by decide) (by decide) (by
   intro m lo hi;exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
 have b:=f.reduce (ueW η low8) dt 0 (by decide)
  (lo8_0 η) 512 g (by decide) (by decide) (by
   intro m lo hi;exact ⟨by omega,power_gap 9 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish j i n (by decide) b
 exact ⟨V,l,u,a⟩
private lemma uBUZ (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  {d c:ℕ}(i:S.e.natDegree=d)(h:d+max d p.natDegree<= c)(k:p.natDegree<64)(dt:S.U.natDegree=1024*S.e.natDegree+2048):
  ∃ V:ℕ,64<= V/\V<=1024/\Axis S 1 (1*1024) c (d+1*(1024*d)) V:=by
 have j:(linear η high8).natDegree<=2048:=ujC η high8 11 (by decide)
 have g:=f.start (ueW η high8) j (hi8 η) 1
 have b:=f.reduce (ueW η low8) dt 0 (by decide)
  (lo8_0 η) 1024 g (by decide) (by decide) (by
   intro m lo hi;exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish i h k (by decide) b
 exact ⟨V,l,u,a⟩
private lemma uBUa (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
  {d c:ℕ}(i:S.e.natDegree=d)(h:d+max d p.natDegree<= c)(k:p.natDegree<64)(dt:S.U.natDegree=2048*S.e.natDegree+1024):
  ∃ V:ℕ,64<= V/\V<=512/\Axis S 1 (1*2048) c (d+1*(2048*d)) V:=by
 have j:(linear η high9).natDegree<=1024:=ujC η high9 10 (by decide)
 have g:=f.start (ueW η high9) j (hi9 η) 1
 have b:=f.reduce (ueW η low9) dt 0 (by decide)
  (lo9_0 η) 512 g (by decide) (by decide) (by
   intro m lo hi;exact ⟨by omega,power_gap 9 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish i h k (by decide) b
 exact ⟨V,l,u,a⟩
private lemma uC8s (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)(dy:S.U.natDegree=1536):Cut S 460:=by
 have t:=f.top;have c:S.e.natDegree+max S.e.natDegree p.natDegree<=2:=by omega
 have dt:S.U.natDegree=1024*S.e.natDegree+512:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt c;obtain ⟨V,lV,uV,w⟩:=uAum η f rfl c (by omega) dt
 apply grid u v w 8 3 1 63 56 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;have b:k.val=0\/k.val=1:=by omega
  have a:k'.val=0\/k'.val=1:=by omega
  rcases b with b|b<;>rcases a with a|a <;>
   simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
private lemma uC8t (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)(dy:S.U.natDegree=2048):Cut S 640:=by
 have t:=f.top
 by_cases d:S.e.natDegree=0
 .obtain ⟨r,hr,q,hq,dq,uq⟩:=rank82 η f d (by omega)
  exact ⟨r,hr,q,hq,by omega,uq⟩
 have c:S.e.natDegree+max S.e.natDegree p.natDegree<=3:=by omega
 have dt:S.U.natDegree=1024*S.e.natDegree+1024:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt c;obtain ⟨V,lV,uV,w⟩:=uBUY η f rfl c (by omega) dt
 by_cases g:V<=319
 .apply grid u v w 5 1 2 63 27 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;have b:k.val=0\/k.val=1\/k.val=2:=by omega
   have a:k'.val=0\/k'.val=1\/k'.val=2:=by omega
   rcases b with b|b|b<;>rcases a with a|a|a <;>
    simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
  .omega
  .decide
 apply grid u v w 11 1 1 319 43 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;have b:k.val=0\/k.val=1:=by omega
  have a:k'.val=0\/k'.val=1:=by omega
  rcases b with b|b<;>rcases a with a|a <;>
   simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
omit [CharP F 2] in
private lemma uC8u (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)(dy:S.U.natDegree=2560):Cut S 810:=by
 have t:=f.top;have a:S.e.natDegree+max S.e.natDegree p.natDegree<=4:=by omega
 have dt:S.U.natDegree=1024*S.e.natDegree+512:=by lia
 obtain ⟨u,v⟩:=f.axes rfl dt a
 apply grid u v (flat S) 5 3 0 511 23 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;ext<;>dsimp only<;>lia
 .omega
 .decide
private lemma uC8v (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)(dy:S.U.natDegree=3072):Cut S 1250:=by
 have t:=f.top
 by_cases z:S.e.natDegree=0
 .have a:S.e.natDegree+max S.e.natDegree p.natDegree<=3:=by omega
  have dt:S.U.natDegree=1024*S.e.natDegree+3072:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt a
  apply grid u v (flat S) 2 6 0 1023 20 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .omega
  .decide
 by_cases d:S.e.natDegree=1
 .have a:S.e.natDegree+max S.e.natDegree p.natDegree<=4:=by omega
  have dt:S.U.natDegree=1024*S.e.natDegree+2048:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt a;obtain ⟨V,lV,uV,w⟩:=uBUZ η f rfl a (by omega) dt
  apply grid u (flat S) w 2 0 1 63 5 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;have c:k.val=0\/k.val=1:=by omega
   have b:k'.val=0\/k'.val=1:=by omega
   rcases c with c|c<;>rcases b with b|b <;>
    simp only[c,b] at eq<;>ext<;>dsimp only<;>omega
  .omega
  .decide
 have a:S.e.natDegree+max S.e.natDegree p.natDegree<=5:=by omega
 have dt:S.U.natDegree=1024*S.e.natDegree+1024:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt a
 apply grid u v (flat S) 8 1 0 1023 17 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;ext<;>dsimp only<;>omega
 .omega
 .decide
private lemma uC8w (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)(dy:S.U.natDegree=3072):Cut S 635:=by
 have t:=f.top;have c:S.e.natDegree+max S.e.natDegree p.natDegree<=2:=by omega
 have dt:S.U.natDegree=2048*S.e.natDegree+1024:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt c;obtain ⟨V,lV,uV,w⟩:=uBUa η f rfl c (by omega) dt
 by_cases d:V<=319
 .apply grid u (flat S) w 12 0 2 63 27 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;have b:k.val=0\/k.val=1\/k.val=2:=by omega
   have a:k'.val=0\/k'.val=1\/k'.val=2:=by omega
   rcases b with b|b|b<;>rcases a with a|a|a <;>
    simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
  .omega
  .decide
 apply grid u (flat S) w 15 0 1 319 29 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;have b:k.val=0\/k.val=1:=by omega
  have a:k'.val=0\/k'.val=1:=by omega
  rcases b with b|b<;>rcases a with a|a <;>
   simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
end
structure Caps52 (H z y m:ℤ):Prop extends Caps46 H z y m where
 level32_52:H=32->15808<=y->16768<=y\/16000+4*z<=y\/m<=11800
 level128_52:H=128->(y<=4352->2*m<=680+y)/\(4608<=y->5376<=y\/2*m<=520+y)
 level64_52:H=64->(y<=8576->3*m<=8448+y->6*m+z<=3*y+11880)/\(548864+16*z<=67*y->9216<=y\/3*m<=8900+y)
 level256_52:H=256->(y=1536→m<=460)/\(y=2048→m<=640)/\(y=2560→m<=810)/\
  (3072<=y->3584<=y\/m<=1250)
 level512_52:H=512->3072<=y->4096<=y\/m<=635
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private lemma uAHN (j i:ℕ)(h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
lemma caps52 (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(j:ℕ)(J e:K[X])(k:J≠0)(g:e≠0)(i:A.secondG B=J^(2^j))(d:B.den=e^(2^j))(num:2^j*J.natDegree=524288+B.den.natDegree)(b:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Caps52 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U b):=by
 intro U;refine ⟨caps46 A B j J e k g i d num b,?_,?_,?_,?_,?_⟩
 .intro c lo
  have l:j=5:=uAHN _ 5 c;subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e k g i d num b low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy;change B.den.natDegree=32*S.e.natDegree at dz;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound;have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases hi:16768<=(U.natDegree:ℤ)
  .exact .inl hi
  right
  by_cases n:16000+4*(B.den.natDegree:ℤ)<=U.natDegree
  .exact .inl n
  have uAp5:=bound _ (f.witness (ukN.u8E emb f (by omega) (by omega)))
  exact .inr (by omega)
 .intro c
  have l:j=7:=uAHN _ 7 c;subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e k g i d num b low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy;change B.den.natDegree=128*S.e.natDegree at dz;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound;have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top;constructor
  .intro low
   have x:=bound _ (f.witness (unp emb f ((S.U.natDegree+680)/2) (.inl (by omega))))
   omega
  intro lo
  by_cases high:5376<=(U.natDegree:ℤ)
  .exact .inl high
  right
  have x:=bound _ (f.witness (unp emb f ((S.U.natDegree+520)/2) (.inr (by omega))))
  omega
 .intro c
  have l:j=6:=uAHN _ 6 c;subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e k g i d num b low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy;change B.den.natDegree=64*S.e.natDegree at dz;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound;have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top;constructor
  .intro lo old
   by_cases top:S.U.natDegree<=6528
   .have x:=bound _ (f.witness (uC83 emb f top))
    omega
   have o:6656<=S.U.natDegree:=by omega
   omega
  intro lo
  by_cases high:9216<=(U.natDegree:ℤ)
  .exact .inl high
  right
  have x:=bound _ (f.witness (uC82 emb f (by omega) (by omega)))
  omega
 .intro c
  have l:j=8:=uAHN _ 8 c;subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e k g i d num b low8 high8 2048
   (by decide) (udv emb low8 9 u4D.1 u4D.2) split8
  change S.U.natDegree=U.natDegree at dy;change B.den.natDegree=256*S.e.natDegree at dz;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound;have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top;refine ⟨?_,?_,?_,?_⟩
  .intro h
   exact bound _ (f.witness (uC8s emb f (by omega)))
  .intro h
   exact bound _ (f.witness (uC8t emb f (by omega)))
  .intro h
   exact bound _ (f.witness (uC8u emb f (by omega)))
  intro m
  by_cases upper:3584<=(U.natDegree:ℤ)
  .exact .inl upper
  exact .inr (bound _ (f.witness (uC8v emb f (by omega))))
 .intro c m
  have l:j=9:=uAHN _ 9 c;subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e k g i d num b low9 high9 1024
   (by decide) (udv emb low9 10 u4E.1 u4E.2) split9
  change S.U.natDegree=U.natDegree at dy;change B.den.natDegree=512*S.e.natDegree at dz;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound;have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
  by_cases upper:4096<=(U.natDegree:ℤ)
  .exact .inl upper
  exact .inr (bound _ (f.witness (uC8w emb f (by omega))))
end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitJMass52
section UnitJPaint65
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
lemma factor {p q:F[X]} {m:ℕ}(h:(p*q).coeff m≠0):
  ∃ i j:ℕ,i+j=m/\p.coeff i≠0/\q.coeff j≠0:=by
 rw[coeff_mul] at h;obtain ⟨⟨i,j⟩,mem,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero h;exact ⟨i,j,Finset.mem_antidiagonal.mp mem,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
lemma bits {p:F[X]}(c:Sparse p) {n:ℕ}(b:p.coeff n≠0)(d:n<128):
  n<=2\/n=4\/n=8\/n=16\/n=32\/n=64:=by
 by_cases a:n<=2
 .exact .inl a
 obtain ⟨i,rfl⟩:=c n (by omega) b
 have k:i<=6:=by
  by_contra! h
  have:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 7<= i by omega)
  omega
 interval_cases i<;>omega
lemma power (p:F[X])(r j:ℕ) :
  (p^(2^j)).coeff (r*2^j)=(p.coeff r)^(2^j):=by
 have c:p=∑n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 conv=>lhs;rw[c,sum_pow_char_pow,finsetSum_coeff]
 rw[Finset.sum_eq_single r]
 .rw[monomial_pow,coeff_monomial,Finsupp.single_eq_same]
 .intro x _ nx
  have b:x*2^j≠r*2^j:=fun h=>nx (Nat.eq_of_mul_eq_mul_right (by positivity) h)
  rw[monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne b.symm]
 intro h;have z:p.coeff r=0:=by by_contra a;exact h (mem_support_iff.mpr a)
 rw[z,map_zero,zero_pow (by positivity),coeff_zero]
private lemma pick20 {a b:F[X]}(d:Sparse a)(e:Sparse b) :
 (a*b).coeff 20=
 (a.coeff 16*b.coeff 4+a.coeff 4*b.coeff 16):=by
 let t:Finset (ℕ×ℕ):={(16,4),(4,16)}
 have c:t⊆Finset.antidiagonal 20:=by
  intro z mem;simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset c]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside;have h:u+v=20:=Finset.mem_antidiagonal.mp mem;simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have i:=bits e (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have f:(a).coeff u≠0:=left_ne_zero_of_mul ne;have g:=bits d f (by omega)
 omega
private lemma pick36 {a b:F[X]}(d:Sparse a)(e:Sparse b) :
 (a*b).coeff 36=
 (a.coeff 32*b.coeff 4+a.coeff 4*b.coeff 32):=by
 let t:Finset (ℕ×ℕ):={(32,4),(4,32)}
 have c:t⊆Finset.antidiagonal 36:=by
  intro z mem;simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset c]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside;have h:u+v=36:=Finset.mem_antidiagonal.mp mem;simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have i:=bits e (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have f:(a).coeff u≠0:=left_ne_zero_of_mul ne;have g:=bits d f (by omega)
 omega
private lemma pick68 {a b:F[X]}(d:Sparse a)(e:Sparse b) :
 (a*b).coeff 68=
 (a.coeff 64*b.coeff 4+a.coeff 4*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,4),(4,64)}
 have c:t⊆Finset.antidiagonal 68:=by
  intro z mem;simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset c]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside;have h:u+v=68:=Finset.mem_antidiagonal.mp mem;simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have i:=bits e (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have f:(a).coeff u≠0:=left_ne_zero_of_mul ne;have g:=bits d f (by omega)
 omega
private lemma pick24 {a b:F[X]}(d:Sparse a)(e:Sparse b) :
 (a*b).coeff 24=
 (a.coeff 16*b.coeff 8+a.coeff 8*b.coeff 16):=by
 let t:Finset (ℕ×ℕ):={(16,8),(8,16)}
 have c:t⊆Finset.antidiagonal 24:=by
  intro z mem;simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset c]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside;have h:u+v=24:=Finset.mem_antidiagonal.mp mem;simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have i:=bits e (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have f:(a).coeff u≠0:=left_ne_zero_of_mul ne;have g:=bits d f (by omega)
 omega
private lemma pick40 {a b:F[X]}(d:Sparse a)(e:Sparse b) :
 (a*b).coeff 40=
 (a.coeff 32*b.coeff 8+a.coeff 8*b.coeff 32):=by
 let t:Finset (ℕ×ℕ):={(32,8),(8,32)}
 have c:t⊆Finset.antidiagonal 40:=by
  intro z mem;simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset c]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside;have h:u+v=40:=Finset.mem_antidiagonal.mp mem;simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have i:=bits e (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have f:(a).coeff u≠0:=left_ne_zero_of_mul ne;have g:=bits d f (by omega)
 omega
private lemma pick72 {a b:F[X]}(d:Sparse a)(e:Sparse b) :
 (a*b).coeff 72=
 (a.coeff 64*b.coeff 8+a.coeff 8*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,8),(8,64)}
 have c:t⊆Finset.antidiagonal 72:=by
  intro z mem;simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset c]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside;have h:u+v=72:=Finset.mem_antidiagonal.mp mem;simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have i:=bits e (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have f:(a).coeff u≠0:=left_ne_zero_of_mul ne;have g:=bits d f (by omega)
 omega
private lemma pick48 {a b:F[X]}(d:Sparse a)(e:Sparse b) :
 (a*b).coeff 48=
 (a.coeff 32*b.coeff 16+a.coeff 16*b.coeff 32):=by
 let t:Finset (ℕ×ℕ):={(32,16),(16,32)}
 have c:t⊆Finset.antidiagonal 48:=by
  intro z mem;simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset c]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside;have h:u+v=48:=Finset.mem_antidiagonal.mp mem;simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have i:=bits e (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have f:(a).coeff u≠0:=left_ne_zero_of_mul ne;have g:=bits d f (by omega)
 omega
private lemma pick80 {a b:F[X]}(d:Sparse a)(e:Sparse b) :
 (a*b).coeff 80=
 (a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,16),(16,64)}
 have c:t⊆Finset.antidiagonal 80:=by
  intro z mem;simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset c]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside;have h:u+v=80:=Finset.mem_antidiagonal.mp mem;simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have i:=bits e (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have f:(a).coeff u≠0:=left_ne_zero_of_mul ne;have g:=bits d f (by omega)
 omega
private lemma pick96 {a b:F[X]}(d:Sparse a)(e:Sparse b) :
 (a*b).coeff 96=
 (a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,32),(32,64)}
 have c:t⊆Finset.antidiagonal 96:=by
  intro z mem;simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset c]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside;have h:u+v=96:=Finset.mem_antidiagonal.mp mem;simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have i:=bits e (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have f:(a).coeff u≠0:=left_ne_zero_of_mul ne;have g:=bits d f (by omega)
 omega
lemma uAG9 {a b c:F[X]}(d:Sparse a)(e:Sparse b)(g:Sparse c) :
 (a*b*c).coeff 112=
 ((a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64)*c.coeff 16+(a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64)*c.coeff 32+(a.coeff 32*b.coeff 16+a.coeff 16*b.coeff 32)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(96,16),(80,32),(48,64)}
 have f:t⊆Finset.antidiagonal 112:=by
  intro z mem;simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset f]
 .simp[add_assoc,t,pick96 d e,pick80 d e,pick48 d e]
 rintro ⟨u,v⟩ mem outside;have j:u+v=112:=Finset.mem_antidiagonal.mp mem;simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have k:=bits g (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have h:(a*b).coeff u≠0:=left_ne_zero_of_mul ne;obtain ⟨r,s,eq1,hr,hs⟩:=factor h;have bs:=bits e hs (by omega)
 have i:=bits d hr (by omega)
 omega
lemma uAG8 {a b c:F[X]}(d:Sparse a)(e:Sparse b)(g:Sparse c) :
 (a*b*c).coeff 104=
 ((a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64)*c.coeff 8+(a.coeff 64*b.coeff 8+a.coeff 8*b.coeff 64)*c.coeff 32+(a.coeff 32*b.coeff 8+a.coeff 8*b.coeff 32)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(96,8),(72,32),(40,64)}
 have f:t⊆Finset.antidiagonal 104:=by
  intro z mem;simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset f]
 .simp[add_assoc,t,pick96 d e,pick72 d e,pick40 d e]
 rintro ⟨u,v⟩ mem outside;have j:u+v=104:=Finset.mem_antidiagonal.mp mem;simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have k:=bits g (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have h:(a*b).coeff u≠0:=left_ne_zero_of_mul ne;obtain ⟨r,s,eq1,hr,hs⟩:=factor h;have bs:=bits e hs (by omega)
 have i:=bits d hr (by omega)
 omega
lemma pick88 {a b c:F[X]}(d:Sparse a)(e:Sparse b)(g:Sparse c) :
 (a*b*c).coeff 88=
 ((a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64)*c.coeff 8+(a.coeff 64*b.coeff 8+a.coeff 8*b.coeff 64)*c.coeff 16+(a.coeff 16*b.coeff 8+a.coeff 8*b.coeff 16)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(80,8),(72,16),(24,64)}
 have f:t⊆Finset.antidiagonal 88:=by
  intro z mem;simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset f]
 .simp[add_assoc,t,pick80 d e,pick72 d e,pick24 d e]
 rintro ⟨u,v⟩ mem outside;have j:u+v=88:=Finset.mem_antidiagonal.mp mem;simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have k:=bits g (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have h:(a*b).coeff u≠0:=left_ne_zero_of_mul ne;obtain ⟨r,s,eq1,hr,hs⟩:=factor h;have bs:=bits e hs (by omega)
 have i:=bits d hr (by omega)
 omega
lemma uAG7 {a b c:F[X]}(d:Sparse a)(e:Sparse b)(g:Sparse c) :
 (a*b*c).coeff 100=
 ((a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64)*c.coeff 4+(a.coeff 64*b.coeff 4+a.coeff 4*b.coeff 64)*c.coeff 32+(a.coeff 32*b.coeff 4+a.coeff 4*b.coeff 32)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(96,4),(68,32),(36,64)}
 have f:t⊆Finset.antidiagonal 100:=by
  intro z mem;simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset f]
 .simp[add_assoc,t,pick96 d e,pick68 d e,pick36 d e]
 rintro ⟨u,v⟩ mem outside;have j:u+v=100:=Finset.mem_antidiagonal.mp mem;simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have k:=bits g (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have h:(a*b).coeff u≠0:=left_ne_zero_of_mul ne;obtain ⟨r,s,eq1,hr,hs⟩:=factor h;have bs:=bits e hs (by omega)
 have i:=bits d hr (by omega)
 omega
lemma pick84 {a b c:F[X]}(d:Sparse a)(e:Sparse b)(g:Sparse c) :
 (a*b*c).coeff 84=
 ((a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64)*c.coeff 4+(a.coeff 64*b.coeff 4+a.coeff 4*b.coeff 64)*c.coeff 16+(a.coeff 16*b.coeff 4+a.coeff 4*b.coeff 16)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(80,4),(68,16),(20,64)}
 have f:t⊆Finset.antidiagonal 84:=by
  intro z mem;simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset f]
 .simp[add_assoc,t,pick80 d e,pick68 d e,pick20 d e]
 rintro ⟨u,v⟩ mem outside;have j:u+v=84:=Finset.mem_antidiagonal.mp mem;simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have k:=bits g (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have h:(a*b).coeff u≠0:=left_ne_zero_of_mul ne;obtain ⟨r,s,eq1,hr,hs⟩:=factor h;have bs:=bits e hs (by omega)
 have i:=bits d hr (by omega)
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJPaint65
