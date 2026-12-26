import ProximityPrize.SubmissionBinaryLower.JGrid53

set_option Elab.async false
section Batch68JPaint65
set_option linter.all false

section UnitJMass52
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
namespace Narrow52
variable {F:Type} [Field F]
section
def base52:List BF64:=[elt 14420655465752952238,elt 4710471732561905925,elt 10831700162888645672,elt 12520946048692256141,elt 6499741950313146293,elt 3163616784797158899,elt 8108592117424070881]
def top52:List BF64:=[elt 5350820038331330747,elt 8613978429838502255,elt 14261670969345297925,elt 12254737762656960975,elt 10182419844843396460,elt 17961042017278059423,elt 17727181491632236913,elt 1]
theorem split (η:BF64 →+* F) [CharP F 2]:
  linear η high5=linear η base52+(linear η top52)^128:=by
 have h:high5=plus base52 (shift 7 top52):=by decide +kernel
 rw[show (128:ℕ)=2^7 by decide,linear_shift,h]
 unfold linear
 rw[lplus]
def BitForm (f:F[X]):Prop:= Sparse f∧f.natDegree≤128
private theorem bits {f:F[X]} (sf:BitForm f) {n:ℕ} (hn:f.coeff n≠0):
  n≤8∨n=16∨n=32∨n=64∨n=128:=by
 by_cases h:n≤8
 ·exact .inl h
 have hi: n≤128:=(le_natDegree_of_ne_zero hn).trans sf.2
 obtain ⟨i,rfl⟩:=sf.1 n (by omega) hn
 have a:4≤ i:=by
  by_contra! t
  have w:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show i≤3 by omega)
  omega
 have b:i≤7:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp hi
 interval_cases i<;>decide
private theorem factor {p q:F[X]} {m:ℕ} (h:(p*q).coeff m≠0):
  ∃ i j:ℕ,i+j=m∧p.coeff i≠0∧q.coeff j≠0:=by
 rw[coeff_mul] at h
 obtain ⟨⟨i,j⟩,mem,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 exact ⟨i,j,Finset.mem_antidiagonal.mp mem,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
private theorem pair {p q:F[X]} (hp:BitForm p) (hq:BitForm q)
  (i j:ℕ) (ij:i=16∧j=32∨i=16∧j=64∨i=32∧j=64):
  (p*q).coeff (i+j)=p.coeff i*q.coeff j+p.coeff j*q.coeff i:=by
 let s:Finset (ℕ×ℕ):={(i,j),(j,i)}
 have sub:s⊆Finset.antidiagonal (i+j):=by
  intro z mem
  simp only[s,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>dsimp only;omega
 rw[coeff_mul,←Finset.sum_subset sub]
 ·simp[s,show i≠j by omega]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=i+j:=Finset.mem_antidiagonal.mp mem
 simp only[s,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have:=bits hp (left_ne_zero_of_mul ne:p.coeff u≠0)
 have:=bits hq (right_ne_zero_of_mul ne:q.coeff v≠0)
 omega
private theorem triple {p q r:F[X]} (hp:BitForm p) (hq:BitForm q) (hr:BitForm r):
  (p*q*r).coeff 112=
   (p.coeff 16*q.coeff 32+p.coeff 32*q.coeff 16)*r.coeff 64+
   ((p.coeff 16*q.coeff 64+p.coeff 64*q.coeff 16)*r.coeff 32+
   (p.coeff 32*q.coeff 64+p.coeff 64*q.coeff 32)*r.coeff 16):=by
 let s:Finset (ℕ×ℕ):={(48,64),(80,32),(96,16)}
 have sub:s⊆Finset.antidiagonal 112:=by
  intro z mem
  simp only[s,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,←Finset.sum_subset sub]
 ·have a:(p*q).coeff 48=_:=pair hp hq 16 32 (by decide)
  have b:(p*q).coeff 80=_:=pair hp hq 16 64 (by decide)
  have c:(p*q).coeff 96=_:=pair hp hq 32 64 (by decide)
  simp[s,a,b,c]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=112:=Finset.mem_antidiagonal.mp mem
 simp only[s,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 obtain ⟨i,j,e,hi,hj⟩:=factor (left_ne_zero_of_mul ne:(p*q).coeff u≠0)
 have bi:=bits hp hi
 have bj:=bits hq hj
 have bv:=bits hr (right_ne_zero_of_mul ne:r.coeff v≠0)
 omega
theorem topBits [CharP F 2] (η:BF64 →+* F):BitForm (linear η top52):=
 ⟨sparse_linear η _,linear_degree_le η _ 7 (by decide)⟩
theorem baseBits [CharP F 2] (η:BF64 →+* F):BitForm (linear η base52):=
 ⟨sparse_linear η _,linear_degree_le η _ 7 (by decide)⟩
theorem lowBits [CharP F 2] (η:BF64 →+* F):BitForm (linear η low5):=
 ⟨sparse_linear η _,linear_degree_le η _ 7 (by decide)⟩
private def minor (a b c:List BF64):BF64:=
 (atIndex a 4*atIndex b 5+atIndex a 5*atIndex b 4)*atIndex c 6+
 ((atIndex a 4*atIndex b 6+atIndex a 6*atIndex b 4)*atIndex c 5+
  (atIndex a 5*atIndex b 6+atIndex a 6*atIndex b 5)*atIndex c 4)
theorem nonzero [CharP F 2] (η:BF64 →+* F):
  (linear η top52*linear η base52*linear η low5).coeff 112≠0:=by
 rw[triple (topBits η) (baseBits η) (lowBits η),
  show (16:ℕ)=2^4 by decide,show (32:ℕ)=2^5 by decide,show (64:ℕ)=2^6 by decide]
 simp only[coeff_linear,←map_mul,←map_add]
 exact (map_ne_zero η).mpr (show minor top52 base52 low5≠0 by decide +kernel)
variable [CharP F 2]
private theorem tiny {a b:F[X]} (ha:a.natDegree≤4) {j:ℕ}
  (nz:(a*b^128).coeff j≠0):∃ k:ℕ,128*k≤j∧j≤128*k+4:=by
 obtain ⟨u,v,e,hu,hv⟩:=factor nz
 obtain ⟨k,hk,_⟩:=support_pow b 7 v hv
 have h: u≤4:=(le_natDegree_of_ne_zero hu).trans ha
 refine ⟨k,?_⟩
 norm_num at hk
 omega
private theorem zeroPair {a p q:F[X]} (ha:a.natDegree≤4) (hp:BitForm p) (hq:BitForm q)
  (b:F[X]) (n:ℕ) (cn:n≤4):
  (a*b^128*(p*q)).coeff (129*n+112)=0:=by
 by_contra nz
 obtain ⟨j,k,e,hj,hk⟩:=factor nz
 obtain ⟨i,lo,hi⟩:=tiny ha hj
 obtain ⟨x,y,hxy,hx,hy⟩:=factor hk
 have bx:=bits hp hx
 have by':=bits hq hy
 have bj:i≤n:=by omega
 have bq:x+y≤256:=by omega
 have li:i=n∨i+1=n:=by omega
 rcases li with rfl|rfl<;>omega
private theorem liveTriple {a p q r:F[X]} (ha:a.natDegree≤4) (an:a≠0)
  (hp:BitForm p) (hq:BitForm q) (hr:BitForm r) (nz:(p*q*r).coeff 112≠0):
  (a*a^128*(p*q*r)).coeff (129*a.natDegree+112)≠0:=by
 have dn:(a*a^128).natDegree=129*a.natDegree:=by
  rw[natDegree_mul an (pow_ne_zero _ an),natDegree_pow]
  omega
 rw[coeff_mul,Finset.sum_eq_single (129*a.natDegree,112)]
 ·exact mul_ne_zero (show (a*a^128).coeff (129*a.natDegree)≠0 by rw[←dn];exact leadingCoeff_ne_zero.mpr (mul_ne_zero an (pow_ne_zero _ an))) nz
 ·rintro ⟨j,k⟩ mem outside
  have e:j+k=129*a.natDegree+112:=Finset.mem_antidiagonal.mp mem
  by_contra h
  obtain ⟨i,lo,hi⟩:=tiny ha (left_ne_zero_of_mul h:(a*a^128).coeff j≠0)
  obtain ⟨u,v,huv,hu,hv⟩:=factor (right_ne_zero_of_mul h:(p*q*r).coeff k≠0)
  obtain ⟨x,y,hxy,hx,hy⟩:=factor hu
  have bx:=bits hp hx
  have by':=bits hq hy
  have bv:=bits hr hv
  have bj:i≤a.natDegree:=by omega
  have bq:x+y+v≤384:=by omega
  have li:i=a.natDegree∨i+1=a.natDegree∨i+2=a.natDegree:=by omega
  apply outside
  rw[Prod.mk.injEq]
  rcases li with hi|hi|hi<;>omega
 ·intro h
  exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
theorem incompatible {a b c d p q r:F[X]}
  (ha:a.natDegree≤4) (hb:b.natDegree≤4) (hc:c.natDegree≤4) (hd:d.natDegree≤4)
  (an:a≠0) (hp:BitForm p) (hq:BitForm q) (hr:BitForm r) (nz:(p*q*r).coeff 112≠0)
  (eq:((a*p+c)*q+(b*p+d))*(a^128*r+b^128)=(a*p+c)*(c^128*r+d^128)):False:=by
 have one:BitForm (1:F[X]):=by
  refine ⟨?_,by simp⟩
  intro n pos hn
  exact False.elim (hn (coeff_eq_zero_of_natDegree_lt (by simpa using pos)))
 have e:a*a^128*(p*q*r)+a*b^128*(p*q)+c*a^128*(q*r)+c*b^128*(q*1)+
   b*a^128*(p*r)+b*b^128*(p*1)+d*a^128*(r*1)+d*b^128*(1*1)=
   a*c^128*(p*r)+a*d^128*(p*1)+c*c^128*(r*1)+c*d^128*(1*1):=by
  linear_combination eq
 have z:=congrArg (fun f:F[X]=>f.coeff (129*a.natDegree+112)) e
 simp only[coeff_add,zeroPair ha hp hq b _ ha,zeroPair hc hq hr a _ ha,
  zeroPair hc hq one b _ ha,zeroPair hb hp hr a _ ha,zeroPair hb hp one b _ ha,
  zeroPair hd hr one a _ ha,zeroPair hd one one b _ ha,zeroPair ha hp hr c _ ha,
  zeroPair ha hp one d _ ha,zeroPair hc hr one c _ ha,zeroPair hc one one d _ ha,add_zero] at z
 exact liveTriple ha an hp hq hr nz z
theorem incompatible53 {b c d p q r:F[X]}
  (hb:b.natDegree≤4) (hc:c.natDegree≤4) (hd:d.natDegree≤4)
  (bn:b≠0) (hp:BitForm p) (hq:BitForm q) (hr:BitForm r) (nz:(p*q*r).coeff 112≠0)
  (dq:q.natDegree≤64) (dr:r.natDegree≤64)
  (eq:(c*q+(b*p+d))*b^128=c*(c^128*r+d^128)):False:=by
 have q2:BitForm (q^2):=⟨hq.1.twist 1,by rw[natDegree_pow];omega⟩
 have r2:BitForm (r^2):=⟨hr.1.twist 1,by rw[natDegree_pow];omega⟩
 have e:b*b^128*(p*q*r)+c*b^128*(q^2*r)+d*b^128*(q*r)=
   c*c^128*(q*r^2)+c*d^128*(q*r):=by
  linear_combination q*r*eq
 have z:=congrArg (fun f:F[X]=>f.coeff (129*b.natDegree+112)) e
 simp only[coeff_add,zeroPair hc q2 hr b _ hb,zeroPair hd hq hr b _ hb,
  zeroPair hc hq r2 c _ hb,zeroPair hc hq hr d _ hb,add_zero] at z
 exact liveTriple hb bn hp hq hr nz z
end
section
open B6407SeedResidue
variable [CharP F 2]
private theorem filterMul (i:ℕ) (p q:F[X]):
  residue 128 i (p*q^128)=residue 128 i p*q^128:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^128).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=support_pow q 7 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%128=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^128).coeff v=0
 ·rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=support_pow q 7 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%128≠i by omega),zero_mul]
private theorem rootAux [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[residue_add,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n%128=i
  ·have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,eq]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c
   have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
   refine ⟨C z*Polynomial.X^(n/128),?_⟩
   rw[h,←C_mul_X_pow_eq_monomial,mul_pow,←map_pow,d,←pow_mul,mul_left_comm,←pow_add,
    show i+n/128*128=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,eq]
  simp[coeff_residue,coeff_monomial,k]
private theorem root [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128∧128*q.natDegree≤p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have bound:(residue 128 i p).natDegree≤p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega
private theorem stratum {A B W p h a b w:F[X]} {i:ℕ}
  (_dA:A.natDegree≤600) (dB:B.natDegree≤600) (dW:W.natDegree≤2048) (dh:h.natDegree=128)
  (e:A*h^128+B=W*p^128)
  (ea:residue 128 i A=Polynomial.X^i*a^128) (eb:residue 128 i B=Polynomial.X^i*b^128)
  (ew:residue 128 i W=Polynomial.X^i*w^128)
  (db:128*b.natDegree≤B.natDegree) (dw:128*w.natDegree≤W.natDegree):
  a*h+b=w*p∧w^128*A=W*a^128∧w^128*B=W*b^128:=by
 have sm:=congrArg (residue 128 i) e
 rw[residue_add,filterMul,filterMul,ea,eb,ew,mul_assoc,mul_assoc,←mul_add] at sm
 have s:=mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R:=F))) sm
 have r:a*h+b=w*p:=by
  have pe:(a*h+b)^(2^7)=(w*p)^(2^7):=by
   rw[add_pow_char_pow _ _ 2,mul_pow,mul_pow]
   exact s
  have z:(a*h+b-w*p)^(2^7)=0:=by rw[sub_pow_char_pow _ _ 7,pe,sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)
 have id:(w^128*A-W*a^128)*h^128=W*b^128-w^128*B:=by
  linear_combination w^128*e-W*s
 have t:w^128*A=W*a^128:=by
  by_contra hn
  have hn':h≠0:=by intro zz;rw[zz,natDegree_zero] at dh;omega
  have top:16384≤((w^128*A-W*a^128)*h^128).natDegree:=by
   rw[natDegree_mul (sub_ne_zero.mpr hn) (pow_ne_zero _ hn'),natDegree_pow,dh]
   omega
  rw[id] at top
  have small: (W*b^128-w^128*B).natDegree≤2648:=by
   apply (natDegree_sub_le _ _).trans
   apply max_le
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
  omega
 rw[t,sub_self,zero_mul] at id
 exact ⟨r,t,(sub_eq_zero.mp id.symm).symm⟩
private theorem obstruction [PerfectRing F 2]
  {A B C₀ D W p e y h l:F[X]}
  (dA:A.natDegree≤600) (dB:B.natDegree≤600) (dC:C₀.natDegree≤600) (dD:D.natDegree≤600)
  (dW:W.natDegree≤2048) (dh:h.natDegree=128) (an:A≠0∨B≠0) (wn:W≠0)
  (e₁:A*h^128+C₀=W*e^128) (e₂:B*h^128+D=W*p^128)
  (mix:(e*y+p)*(A*l+B)=e*(C₀*l+D))
  (sh:BitForm h) (sy:BitForm y) (sl:BitForm l) (nz:(h*y*l).coeff 112≠0)
  (dy:y.natDegree≤64) (dl:l.natDegree≤64):False:=by
 let T:=if A=0 then B else A
 have tn:T≠0:=by unfold T;split<;>tauto
 let i:=T.natDegree%128
 obtain ⟨a,ea,da⟩:=root i A
 obtain ⟨b,eb,db⟩:=root i B
 obtain ⟨c,ec,dc⟩:=root i C₀
 obtain ⟨d,ed,dd⟩:=root i D
 obtain ⟨w,ew,dw⟩:=root i W
 have nz₁:a≠0∨b≠0:=by
  by_contra! z
  have top:T.coeff T.natDegree≠0:=leadingCoeff_ne_zero.mpr tn
  have eq: (residue 128 i T).coeff T.natDegree=T.coeff T.natDegree:=by
   rw[coeff_residue,ite_eq_left rfl]
  have tr:residue 128 i T=0:=by
   unfold T
   split
   ·rw[eb,z.2,zero_pow (by decide:(128:ℕ)≠0),mul_zero]
   rw[ea,z.1,zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  rw[tr,coeff_zero] at eq
  exact top eq.symm
 obtain ⟨x₁,x₂,x₃⟩:=stratum dA dC dW dh e₁ ea ec ew dc dw
 obtain ⟨y₁,y₂,y₃⟩:=stratum dB dD dW dh e₂ eb ed ew dd dw
 have rel:((a*h+c)*y+(b*h+d))*(a^128*l+b^128)=(a*h+c)*(c^128*l+d^128):=by
  rw[x₁,y₁]
  apply mul_left_cancel₀ wn
  linear_combination w*w^128*mix-w*(e*y+p)*l*x₂-w*(e*y+p)*y₂+w*e*l*x₃+w*e*y₃
 by_cases az:a=0
 ·simp only[az,zero_pow (by decide:(128:ℕ)≠0),zero_mul,zero_add] at rel
  exact incompatible53 (b:=b) (c:=c) (d:=d) (by omega) (by omega) (by omega)
   (nz₁.resolve_left (not_not.mpr az)) sh sy sl nz dy dl rel
 exact incompatible (a:=a) (b:=b) (c:=c) (d:=d) (by omega) (by omega) (by omega)
  (by omega) az sh sy sl nz rel
theorem projected [PerfectRing F 2] (η:BF64 →+* F)
  {A B C₀ D W p e U:F[X]}
  (dA:A.natDegree≤435) (dB:B.natDegree≤435) (dC:C₀.natDegree≤435) (dD:D.natDegree≤435)
  (lo:15808≤U.natDegree) (wn:W≠0)
  (e₁:A*linear η high5+C₀=W*e^128) (e₂:B*linear η high5+D=W*U)
  (eu:U=linear η low5*e^128+p^128) (mix:p*B=e*D):False:=by
 have dW:W.natDegree≤2048:=by
  have un:U≠0:=by intro zu;rw[zu,natDegree_zero] at lo;omega
  have dl:(B*linear η high5+D).natDegree≤435+16384:=by
   apply (natDegree_add_le _ _).trans
   exact max_le (natDegree_mul_le.trans (Nat.add_le_add dB (linear_degree_le η high5 14
    (by decide)))) (by omega)
  rw[e₂,natDegree_mul wn un] at dl
  omega
 let y:=linear η base52
 let h:=linear η top52
 let l:=linear η low5
 have dy:y.natDegree≤64:=linear_degree_le η base52 6 (by decide)
 have dh:h.natDegree=128:=linear_degree η top52 7 (by decide) (by decide +kernel)
 have dl:l.natDegree≤64:=linear_degree_le η low5 6 (by decide)
 have dB':(B-A*l).natDegree≤499:=(natDegree_sub_le _ _).trans (max_le (by omega)
  (natDegree_mul_le.trans (Nat.add_le_add dA dl)))
 have dC':(C₀+A*y).natDegree≤499:=(natDegree_add_le _ _).trans (max_le (by omega)
  (natDegree_mul_le.trans (Nat.add_le_add dA dy)))
 have dD':(D-C₀*l+(B-A*l)*y).natDegree≤600:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_sub_le _ _).trans (max_le (by omega) ?_)) ?_
  ·exact natDegree_mul_le.trans ((Nat.add_le_add dC dl).trans (by decide))
  exact natDegree_mul_le.trans ((Nat.add_le_add dB' dy).trans (by decide))
 have an:A≠0∨B-A*l≠0:=by
  by_contra! z
  have un:U≠0:=by intro zu;rw[zu,natDegree_zero] at lo;omega
  have bz:B=0:=by simpa [z.1] using z.2
  rw[bz,zero_mul,zero_add] at e₂
  rw[e₂,natDegree_mul wn un] at dD
  omega
 rw[split η] at e₁ e₂
 change A*(y+h^128)+C₀=W*e^128 at e₁
 change B*(y+h^128)+D=W*U at e₂
 change U=l*e^128+p^128 at eu
 rw[eu] at e₂
 apply obstruction (A:=A) (B:=B-A*l) (C₀:=C₀+A*y) (D:=D-C₀*l+(B-A*l)*y)
  (e:=e) (p:=p) (by omega) (by omega) (by omega) dD' dW dh an wn
  _ _ _ (topBits η) (baseBits η) (lowBits η) (nonzero η) dy dl
 ·linear_combination e₁
 ·linear_combination e₂-l*e₁
 linear_combination mix
end
section
variable {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Hi" => linear η high5
local notation "Lo" => linear η low5
attribute [local irreducible] linear
private theorem packed (f:Frame S 128 16384 Hi Lo p)
  (de:S.e.natDegree≤145) (dp:p.natDegree≤145):
  Packed S 1 0 145 Hi∧Packed S 1 0 145 1:=by
 constructor
 ·refine ⟨here S.e*C Hi-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   refine max_le (natDegree_mul_le.trans ?_) ((here_deg _).trans dp)
   rw[natDegree_C,add_zero]
   exact (here_deg _).trans de
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  rw[map_sub,map_mul,see_here,see_here,see_eval,pow_zero,one_mul,pow_one]
  change S.e.eval₂ σ x*(Hi).eval₂ σ (x+y)=_
  rw[f.high R σ x y]
  linear_combination hJ
 refine ⟨here S.e,(here_deg _).trans de,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_one,mul_one,pow_one,pow_zero,one_mul,see_here]
private theorem mix [CharP F 2] (f:Frame S 128 16384 Hi Lo p)
  (de:S.e.natDegree≤145) (dp:p.natDegree≤145)
  (no: ¬ Cut S ((16819+S.U.natDegree)/3)) {B D W:F[X]} (dB:B.natDegree≤435) (dD:D.natDegree≤435)
  (e₂:B*Hi+D=W*S.U):p*B=S.e*D:=by
 by_contra n
 apply no
 refine ⟨1,by decide,p*B-S.e*D,sub_ne_zero.mpr n,?_,?_⟩
 ·apply (natDegree_sub_le _ _).trans_lt
  apply max_lt
  ·exact natDegree_mul_le.trans_lt ((Nat.add_le_add dp dB).trans_lt (by omega))
  exact natDegree_mul_le.trans_lt ((Nat.add_le_add de dD).trans_lt (by omega))
 intro R _ _ σ x y nil hJ hU he
 rw[pow_one] at nil
 have z:p*B-S.e*D=S.J*B-S.e*W*S.U:=by rw[f.ej];linear_combination -S.e*e₂
 rw[nil,add_zero,z,map_sub,map_mul,map_mul]
 have hv:(eval₂RingHom σ x) S.J=0:=hJ
 have hu:(eval₂RingHom σ x) S.U=0:=hU
 rw[hv,hu,zero_mul,mul_zero,sub_zero]
variable [CharP F 2] [PerfectRing F 2]
private theorem narrow (f:Frame S 128 16384 Hi Lo p)
  (lo:15808≤S.U.natDegree) (hi:S.e.natDegree≤145) (dp:p.natDegree≤145)
  (no: ¬ Cut S ((16819+S.U.natDegree)/3)) {A B C₀ D:F[X]}
  (dA:A.natDegree≤435) (dB:B.natDegree≤435) (dC:C₀.natDegree≤435) (dD:D.natDegree≤435)
  (eq:(A*Hi+C₀)*S.U=(B*Hi+D)*S.e^S.ℓ):A=0∧B=0∧C₀=0∧D=0:=by
 have ex:S.e^S.ℓ∣A*Hi+C₀:= f.redU.symm.dvd_of_dvd_mul_right ⟨B*Hi+D,by rw[eq,mul_comm]⟩
 obtain ⟨W,hw⟩:=ex
 rw[mul_comm (S.e^S.ℓ)] at hw
 have hx:B*Hi+D=W*S.U:=by
  apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en)
  rw[←eq,hw]
  ring
 have dh:(Hi).natDegree=16384:=linear_degree η high5 14 degreeCheck67high5.1 degreeCheck67high5.2
 have nh:Hi≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 by_cases wn:W=0
 ·have low (a c:F[X]) (dc:c.natDegree≤435) (he:a*Hi+c=0):a=0∧c=0:=by
   by_cases az:a=0
   ·exact ⟨az,by simpa [az] using he⟩
   have dl:c.natDegree<(a*Hi).natDegree:=by rw[natDegree_mul az nh,dh];omega
   have d':=(natDegree_add_eq_left_of_natDegree_lt dl)
   rw[he,natDegree_zero,natDegree_mul az nh,dh] at d'
   omega
  rw[wn,zero_mul] at hw hx
  obtain ⟨a,c⟩:=low A C₀ dC hw
  obtain ⟨b,d⟩:=low B D dD hx
  exact ⟨a,b,c,d⟩
 rw[f.len] at hw
 exact False.elim (projected η dA dB dC dD lo wn hw hx
  (by rw[f.eu,f.len]) (mix η f hi dp no dB dD hx))
private theorem independent (f:Frame S 128 16384 Hi Lo p)
  (lo:15808≤S.U.natDegree) (hi:S.e.natDegree≤145) (dp:p.natDegree≤145)
  (no: ¬ Cut S ((16819+S.U.natDegree)/3))
  (w:Bool × Bool × Fin (435+1) → F) (hn:w≠0):
  (∑ i,C (w i)*square Hi 1 S.U (S.e^S.ℓ) 435 i)≠0:=by
 let r (i j:Bool):=row (fun t => w (i,j,t))
 let g (i:Bool) := ∑ j,pick S.U (S.e^S.ℓ) j*r i j
 have eq:(∑ i,C (w i)*square Hi 1 S.U (S.e^S.ℓ) 435 i)=∑ i,pick Hi 1 i*g i:=by
  rw[Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw[Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold r row
  rw[Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold square
  ring
 rw[eq]
 intro z
 simp only[g,Fintype.sum_bool,pick,ite_true,Bool.false_eq_true,ite_false] at z
 have rd (i j:Bool):(r i j).natDegree≤435:=row_deg _
 obtain ⟨a,b,c,d⟩:=narrow η f lo hi dp no (rd true true)
  (show (-(r true false)).natDegree≤435 by rw[natDegree_neg];exact rd _ _)
  (rd false true)
  (show (-(r false false)).natDegree≤435 by rw[natDegree_neg];exact rd _ _)
  (by linear_combination z)
 have zr:∀ i j,r i j=0:=by
  rintro (_|_) (_|_)
  ·exact neg_eq_zero.mp d
  ·exact c
  ·exact neg_eq_zero.mp b
  exact a
 apply hn
 funext ⟨i,j,t⟩
 exact row_zero _ (zr i j) t
theorem price32 (f:Frame S 128 16384 Hi Lo p)
  (lo:15808≤S.U.natDegree) (hi:S.U.natDegree≤18560):Cut S ((16819+S.U.natDegree)/3):=by
 have t:=f.top
 have de:S.e.natDegree≤145:=by omega
 have dp:p.natDegree≤145:=by omega
 obtain ⟨ph,po⟩:=packed η f de dp
 have dh:(Hi).natDegree=16384:=linear_degree η high5 14 degreeCheck67high5.1 degreeCheck67high5.2
 by_contra no
 obtain ⟨_,_,pu,pe⟩:=f.pack le_rfl
 let P:=square Hi 1 S.U (S.e^S.ℓ) 435
 have pk (z):Packed S 1 S.ℓ (145+435) (P z):=by
  have a:Packed S 1 0 145 (pick Hi 1 z.1):=by unfold pick;split;exact ph;exact po
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pe
  simpa [P,square] using ((a.mul b).shift z.2.2.val).raise
   (show 145+0+z.2.2.val≤145+435 by omega)
 have top (z):(P z).natDegree≤16384+S.U.natDegree+435:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   apply Nat.add_le_add
   ·unfold pick
    split
    ·exact dh.le
    simp
   unfold pick
   split
   ·exact le_rfl
   rw[natDegree_pow,f.len]
   omega
  rw[natDegree_X_pow];omega
 have count:(145+435+1)*3<Fintype.card (Bool × Bool × Fin (435+1)):=by
  simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  decide
 obtain ⟨q,hq,dq,cut⟩:=interpolateWith S P 1 S.ℓ (145+435) 3 _ pk top
  (independent η f (by omega) de dp no) (by rw[f.len];decide) count
 exact no ⟨3,by decide,q,hq,by omega,cut⟩
end
end Narrow52
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
private def vec8:List BF64:=[elt 8579163616932992086,elt 14201539980197455030,elt 380895073862046077,elt 15005724791827166294]
private theorem hi8:readVec η 6 vec8 (linear η high8)=1:=by
 rw[read_linear,show dot 6 vec8 high8=1 by decide +kernel,map_one]
private theorem lo8_0:readVec η 6 vec8 ((linear η low8)^(2^0))=0:=by
 rw[linear_shift,read_linear,show dot 6 vec8 (shift 0 low8)=0 by decide +kernel,map_zero]
private theorem lo8_1:readVec η 6 vec8 ((linear η low8)^(2^1))=0:=by
 rw[linear_shift,read_linear,show dot 6 vec8 (shift 1 low8)=0 by decide +kernel,map_zero]
private def vec9:List BF64:=[elt 12896990603122257228,elt 9652093818385525639]
private theorem hi9:readVec η 6 vec9 (linear η high9)=1:=by
 rw[read_linear,show dot 6 vec9 high9=1 by decide +kernel,map_one]
private theorem lo9_0:readVec η 6 vec9 ((linear η low9)^(2^0))=0:=by
 rw[linear_shift,read_linear,show dot 6 vec9 (shift 0 low9)=0 by decide +kernel,map_zero]
private theorem axis8_1024 (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  {d c:ℕ} (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=1024*S.e.natDegree+1024):
  ∃ V:ℕ,64≤ V∧V≤512∧Axis S 1 (2*1024) c (d+2*(1024*d)) V:=by
 have hd:(linear η high8).natDegree≤2048:=linear_degree_le η high8 11 (by decide)
 have st2:=f.start (sparse_linear η high8) hd (hi8 η) 2
 have st1:=f.reduce (sparse_linear η low8) dt 1 (by decide)
  (lo8_1 η) 1024 st2 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
 have st0:=f.reduce (sparse_linear η low8) dt 0 (by decide)
  (lo8_0 η) 512 st1 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 9 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
 exact ⟨V,l,u,a⟩
private theorem axis8_2048 (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  {d c:ℕ} (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=1024*S.e.natDegree+2048):
  ∃ V:ℕ,64≤ V∧V≤1024∧Axis S 1 (1*1024) c (d+1*(1024*d)) V:=by
 have hd:(linear η high8).natDegree≤2048:=linear_degree_le η high8 11 (by decide)
 have st1:=f.start (sparse_linear η high8) hd (hi8 η) 1
 have st0:=f.reduce (sparse_linear η low8) dt 0 (by decide)
  (lo8_0 η) 1024 st1 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
 exact ⟨V,l,u,a⟩
private theorem axis9_1024 (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
  {d c:ℕ} (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=2048*S.e.natDegree+1024):
  ∃ V:ℕ,64≤ V∧V≤512∧Axis S 1 (1*2048) c (d+1*(2048*d)) V:=by
 have hd:(linear η high9).natDegree≤1024:=linear_degree_le η high9 10 (by decide)
 have st1:=f.start (sparse_linear η high9) hd (hi9 η) 1
 have st0:=f.reduce (sparse_linear η low9) dt 0 (by decide)
  (lo9_0 η) 512 st1 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 9 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
 exact ⟨V,l,u,a⟩
private theorem price1536 (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (dy:S.U.natDegree=1536):Cut S 460:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤2:=by omega
 have dt:S.U.natDegree=1024*S.e.natDegree+512:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=extra8_512 η f rfl cc (by omega) dt
 apply grid u v w 8 3 1 63 56 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0∨k.val=1:=by omega
  have hk':k'.val=0∨k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
   simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem price2048 (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (dy:S.U.natDegree=2048):Cut S 640:=by
 have t:=f.top
 by_cases ed:S.e.natDegree=0
 ·obtain ⟨r,hr,q,hq,dq,uq⟩:=rank82 η f ed (by omega)
  exact ⟨r,hr,q,hq,by omega,uq⟩
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤3:=by omega
 have dt:S.U.natDegree=1024*S.e.natDegree+1024:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=axis8_1024 η f rfl cc (by omega) dt
 by_cases small:V≤319
 ·apply grid u v w 5 1 2 63 27 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1∨k.val=2:=by omega
   have hk':k'.val=0∨k'.val=1∨k'.val=2:=by omega
   rcases hk with hk|hk|hk<;>rcases hk' with hk'|hk'|hk' <;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply grid u v w 11 1 1 319 43 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0∨k.val=1:=by omega
  have hk':k'.val=0∨k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
   simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
omit [CharP F 2] in
private theorem price2560 (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (dy:S.U.natDegree=2560):Cut S 810:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤4:=by omega
 have dt:S.U.natDegree=1024*S.e.natDegree+512:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 5 3 0 511 23 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem price3072 (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (dy:S.U.natDegree=3072):Cut S 1250:=by
 have t:=f.top
 by_cases z:S.e.natDegree=0
 ·have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤3:=by omega
  have dt:S.U.natDegree=1024*S.e.natDegree+3072:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  apply grid u v (flat S) 2 6 0 1023 20 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases one:S.e.natDegree=1
 ·have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤4:=by omega
  have dt:S.U.natDegree=1024*S.e.natDegree+2048:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt cc
  obtain ⟨V,lV,uV,w⟩:=axis8_2048 η f rfl cc (by omega) dt
  apply grid u (flat S) w 2 0 1 63 5 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1:=by omega
   have hk':k'.val=0∨k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤5:=by omega
 have dt:S.U.natDegree=1024*S.e.natDegree+1024:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 8 1 0 1023 17 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem price3072high (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
  (dy:S.U.natDegree=3072):Cut S 635:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤2:=by omega
 have dt:S.U.natDegree=2048*S.e.natDegree+1024:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=axis9_1024 η f rfl cc (by omega) dt
 by_cases small:V≤319
 ·apply grid u (flat S) w 12 0 2 63 27 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1∨k.val=2:=by omega
   have hk':k'.val=0∨k'.val=1∨k'.val=2:=by omega
   rcases hk with hk|hk|hk<;>rcases hk' with hk'|hk'|hk' <;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply grid u (flat S) w 15 0 1 319 29 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0∨k.val=1:=by omega
  have hk':k'.val=0∨k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
   simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
end
structure Caps52 (H z y m:ℤ):Prop extends Caps46 H z y m where
 level32_52:H=32→15808≤y→16768≤y∨16000+4*z≤y∨m≤11800
 level128_52:H=128→(y≤4352→2*m≤680+y)∧(4608≤y→5376≤y∨2*m≤520+y)
 level64_52:H=64→(y≤8576→3*m≤8448+y→6*m+z≤3*y+11880)∧(548864+16*z≤67*y→9216≤y∨3*m≤8900+y)
 level256_52:H=256→(y=1536→m≤460)∧(y=2048→m≤640)∧(y=2560→m≤810)∧
  (3072≤y→3584≤y∨m≤1250)
 level512_52:H=512→3072≤y→4096≤y∨m≤635
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem pow_eq52 (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem caps52 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Caps52 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U sites):=by
 intro U
 refine ⟨caps46 A B j J e jn en gd ed num sites,?_,?_,?_,?_,?_⟩
 ·intro hh lo
  have hp:j=5:=pow_eq52 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (linear_degree emb low5 6 degreeCheck67low5.1 degreeCheck67low5.2) split5
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases hi:16768≤(U.natDegree:ℤ)
  ·exact .inl hi
  right
  by_cases gap:16000+4*(B.den.natDegree:ℤ)≤U.natDegree
  ·exact .inl gap
  have bound32:=bound _ (f.witness (Narrow52.price32 emb f (by omega) (by omega)))
  exact .inr (by omega)
 ·intro hh
  have hp:j=7:=pow_eq52 _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (linear_degree emb low7 8 degreeCheck67low7.1 degreeCheck67low7.2) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  constructor
  ·intro low
   have x:=bound _ (f.witness (price128 emb f ((S.U.natDegree+680)/2) (.inl (by omega))))
   omega
  intro lo
  by_cases high:5376≤(U.natDegree:ℤ)
  ·exact .inl high
  right
  have x:=bound _ (f.witness (price128 emb f ((S.U.natDegree+520)/2) (.inr (by omega))))
  omega
 ·intro hh
  have hp:j=6:=pow_eq52 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (linear_degree emb low6 7 degreeCheck67low6.1 degreeCheck67low6.2) split6
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=64*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  constructor
  ·intro lo old
   by_cases top:S.U.natDegree≤6528
   ·have x:=bound _ (f.witness (price64mid emb f top))
    omega
   have yb:6656≤S.U.natDegree:=by omega
   omega
  intro lo
  by_cases high:9216≤(U.natDegree:ℤ)
  ·exact .inl high
  right
  have x:=bound _ (f.witness (price64big emb f (by omega) (by omega)))
  omega
 ·intro hh
  have hp:j=8:=pow_eq52 _ 8 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
   (by decide) (linear_degree emb low8 9 degreeCheck67low8.1 degreeCheck67low8.2) split8
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  refine ⟨?_,?_,?_,?_⟩
  ·intro h
   exact bound _ (f.witness (price1536 emb f (by omega)))
  ·intro h
   exact bound _ (f.witness (price2048 emb f (by omega)))
  ·intro h
   exact bound _ (f.witness (price2560 emb f (by omega)))
  intro lower
  by_cases upper:3584≤(U.natDegree:ℤ)
  ·exact .inl upper
  exact .inr (bound _ (f.witness (price3072 emb f (by omega))))
 ·intro hh lower
  have hp:j=9:=pow_eq52 _ 9 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e jn en gd ed num sites low9 high9 1024
   (by decide) (linear_degree emb low9 10 degreeCheck67low9.1 degreeCheck67low9.2) split9
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=512*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
  by_cases upper:4096≤(U.natDegree:ℤ)
  ·exact .inl upper
  exact .inr (bound _ (f.witness (price3072high emb f (by omega))))
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitJMass52

section UnitJPaint65
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
open Polynomial B6444Field Narrow52
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
theorem factor {p q:F[X]} {m:ℕ} (h:(p*q).coeff m≠0):
  ∃ i j:ℕ,i+j=m∧p.coeff i≠0∧q.coeff j≠0:=by
 rw[coeff_mul] at h
 obtain ⟨⟨i,j⟩,mem,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 exact ⟨i,j,Finset.mem_antidiagonal.mp mem,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
theorem bits {p:F[X]} (hp:Sparse p) {n:ℕ} (hn:p.coeff n≠0) (hi:n<128):
  n≤2∨n=4∨n=8∨n=16∨n=32∨n=64:=by
 by_cases low:n≤2
 ·exact .inl low
 obtain ⟨i,rfl⟩:=hp n (by omega) hn
 have k:i≤6:=by
  by_contra! h
  have:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 7≤ i by omega)
  omega
 interval_cases i<;>omega
theorem power (p:F[X]) (r j:ℕ) :
  (p^(2^j)).coeff (r*2^j)=(p.coeff r)^(2^j):=by
 have eq:p=∑n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 conv => lhs; rw[eq,sum_pow_char_pow,finsetSum_coeff]
 rw[Finset.sum_eq_single r]
 ·rw[monomial_pow,coeff_monomial,Finsupp.single_eq_same]
 ·intro x _ nx
  have dif:x*2^j≠r*2^j:=fun h=>nx (Nat.eq_of_mul_eq_mul_right (by positivity) h)
  rw[monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne dif.symm]
 intro h
 have z:p.coeff r=0:=by by_contra a;exact h (mem_support_iff.mpr a)
 rw[z,map_zero,zero_pow (by positivity),coeff_zero]
private theorem pick20 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 20=
 (a.coeff 16*b.coeff 4+a.coeff 4*b.coeff 16):=by
 let t:Finset (ℕ×ℕ):={(16,4),(4,16)}
 have sub:t⊆Finset.antidiagonal 20:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,←Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=20:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem pick36 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 36=
 (a.coeff 32*b.coeff 4+a.coeff 4*b.coeff 32):=by
 let t:Finset (ℕ×ℕ):={(32,4),(4,32)}
 have sub:t⊆Finset.antidiagonal 36:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,←Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=36:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem pick68 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 68=
 (a.coeff 64*b.coeff 4+a.coeff 4*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,4),(4,64)}
 have sub:t⊆Finset.antidiagonal 68:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,←Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=68:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem pick24 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 24=
 (a.coeff 16*b.coeff 8+a.coeff 8*b.coeff 16):=by
 let t:Finset (ℕ×ℕ):={(16,8),(8,16)}
 have sub:t⊆Finset.antidiagonal 24:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,←Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=24:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem pick40 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 40=
 (a.coeff 32*b.coeff 8+a.coeff 8*b.coeff 32):=by
 let t:Finset (ℕ×ℕ):={(32,8),(8,32)}
 have sub:t⊆Finset.antidiagonal 40:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,←Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=40:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem pick72 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 72=
 (a.coeff 64*b.coeff 8+a.coeff 8*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,8),(8,64)}
 have sub:t⊆Finset.antidiagonal 72:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,←Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=72:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem pick48 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 48=
 (a.coeff 32*b.coeff 16+a.coeff 16*b.coeff 32):=by
 let t:Finset (ℕ×ℕ):={(32,16),(16,32)}
 have sub:t⊆Finset.antidiagonal 48:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,←Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=48:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem pick80 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 80=
 (a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,16),(16,64)}
 have sub:t⊆Finset.antidiagonal 80:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,←Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=80:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem pick96 {a b:F[X]} (ha:Sparse a) (hb:Sparse b) :
 (a*b).coeff 96=
 (a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,32),(32,64)}
 have sub:t⊆Finset.antidiagonal 96:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,←Finset.sum_subset sub]
 ·simp[add_assoc,t]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=96:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
theorem pick112 {a b c:F[X]} (ha:Sparse a) (hb:Sparse b) (hc:Sparse c) :
 (a*b*c).coeff 112=
 ((a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64)*c.coeff 16+(a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64)*c.coeff 32+(a.coeff 32*b.coeff 16+a.coeff 16*b.coeff 32)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(96,16),(80,32),(48,64)}
 have sub:t⊆Finset.antidiagonal 112:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,←Finset.sum_subset sub]
 ·simp[add_assoc,t,pick96 ha hb,pick80 ha hb,pick48 ha hb]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=112:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hc (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have hu:(a*b).coeff u≠0:=left_ne_zero_of_mul ne
 obtain ⟨r,s,eq1,hr,hs⟩:=factor hu
 have bs:=bits hb hs (by omega)
 have bx:=bits ha hr (by omega)
 omega
theorem pick104 {a b c:F[X]} (ha:Sparse a) (hb:Sparse b) (hc:Sparse c) :
 (a*b*c).coeff 104=
 ((a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64)*c.coeff 8+(a.coeff 64*b.coeff 8+a.coeff 8*b.coeff 64)*c.coeff 32+(a.coeff 32*b.coeff 8+a.coeff 8*b.coeff 32)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(96,8),(72,32),(40,64)}
 have sub:t⊆Finset.antidiagonal 104:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,←Finset.sum_subset sub]
 ·simp[add_assoc,t,pick96 ha hb,pick72 ha hb,pick40 ha hb]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=104:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hc (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have hu:(a*b).coeff u≠0:=left_ne_zero_of_mul ne
 obtain ⟨r,s,eq1,hr,hs⟩:=factor hu
 have bs:=bits hb hs (by omega)
 have bx:=bits ha hr (by omega)
 omega
theorem pick88 {a b c:F[X]} (ha:Sparse a) (hb:Sparse b) (hc:Sparse c) :
 (a*b*c).coeff 88=
 ((a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64)*c.coeff 8+(a.coeff 64*b.coeff 8+a.coeff 8*b.coeff 64)*c.coeff 16+(a.coeff 16*b.coeff 8+a.coeff 8*b.coeff 16)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(80,8),(72,16),(24,64)}
 have sub:t⊆Finset.antidiagonal 88:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,←Finset.sum_subset sub]
 ·simp[add_assoc,t,pick80 ha hb,pick72 ha hb,pick24 ha hb]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=88:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hc (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have hu:(a*b).coeff u≠0:=left_ne_zero_of_mul ne
 obtain ⟨r,s,eq1,hr,hs⟩:=factor hu
 have bs:=bits hb hs (by omega)
 have bx:=bits ha hr (by omega)
 omega
theorem pick100 {a b c:F[X]} (ha:Sparse a) (hb:Sparse b) (hc:Sparse c) :
 (a*b*c).coeff 100=
 ((a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64)*c.coeff 4+(a.coeff 64*b.coeff 4+a.coeff 4*b.coeff 64)*c.coeff 32+(a.coeff 32*b.coeff 4+a.coeff 4*b.coeff 32)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(96,4),(68,32),(36,64)}
 have sub:t⊆Finset.antidiagonal 100:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,←Finset.sum_subset sub]
 ·simp[add_assoc,t,pick96 ha hb,pick68 ha hb,pick36 ha hb]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=100:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hc (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have hu:(a*b).coeff u≠0:=left_ne_zero_of_mul ne
 obtain ⟨r,s,eq1,hr,hs⟩:=factor hu
 have bs:=bits hb hs (by omega)
 have bx:=bits ha hr (by omega)
 omega
theorem pick84 {a b c:F[X]} (ha:Sparse a) (hb:Sparse b) (hc:Sparse c) :
 (a*b*c).coeff 84=
 ((a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64)*c.coeff 4+(a.coeff 64*b.coeff 4+a.coeff 4*b.coeff 64)*c.coeff 16+(a.coeff 16*b.coeff 4+a.coeff 4*b.coeff 16)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(80,4),(68,16),(20,64)}
 have sub:t⊆Finset.antidiagonal 84:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,←Finset.sum_subset sub]
 ·simp[add_assoc,t,pick80 ha hb,pick68 ha hb,pick20 ha hb]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=84:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have hv:=bits hc (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have hu:(a*b).coeff u≠0:=left_ne_zero_of_mul ne
 obtain ⟨r,s,eq1,hr,hs⟩:=factor hu
 have bs:=bits hb hs (by omega)
 have bx:=bits ha hr (by omega)
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
end UnitJPaint65
end Batch68JPaint65

section Batch68JQuart65
set_option linter.all false

section UnitJRank65
set_option maxHeartbeats 9000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
open Polynomial B6444Field Narrow52
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
theorem tile0 (η:BF64 →+* F):
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 112=η (elt 12920366921436690840) ∧
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 104=η (elt 15065229610042406734) ∧
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 88=η (elt 18390192833814450996) ∧
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 100=η (elt 6158588192623893190) ∧
 ((linear η top52)*(linear η base52)^2*(linear η low5)^4).coeff 84=η (elt 11145544052601001971):=by
 have h2top52pow0 : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact coeff_linear η top52 2
 have h3top52pow0 : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact coeff_linear η top52 3
 have h4top52pow0 : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact coeff_linear η top52 4
 have h5top52pow0 : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact coeff_linear η top52 5
 have h6top52pow0 : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact coeff_linear η top52 6
 have h2base52pow1 : ((linear η base52)^2).coeff 4=η ((atIndex base52 1)^2):=by
  have eq:=power (linear η base52) (2^1) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h3base52pow1 : ((linear η base52)^2).coeff 8=η ((atIndex base52 2)^2):=by
  have eq:=power (linear η base52) (2^2) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h4base52pow1 : ((linear η base52)^2).coeff 16=η ((atIndex base52 3)^2):=by
  have eq:=power (linear η base52) (2^3) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h5base52pow1 : ((linear η base52)^2).coeff 32=η ((atIndex base52 4)^2):=by
  have eq:=power (linear η base52) (2^4) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h6base52pow1 : ((linear η base52)^2).coeff 64=η ((atIndex base52 5)^2):=by
  have eq:=power (linear η base52) (2^5) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h2low5pow2 : ((linear η low5)^4).coeff 4=η ((atIndex low5 0)^4):=by
  have eq:=power (linear η low5) (2^0) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h3low5pow2 : ((linear η low5)^4).coeff 8=η ((atIndex low5 1)^4):=by
  have eq:=power (linear η low5) (2^1) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h4low5pow2 : ((linear η low5)^4).coeff 16=η ((atIndex low5 2)^4):=by
  have eq:=power (linear η low5) (2^2) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h5low5pow2 : ((linear η low5)^4).coeff 32=η ((atIndex low5 3)^4):=by
  have eq:=power (linear η low5) (2^3) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h6low5pow2 : ((linear η low5)^4).coeff 64=η ((atIndex low5 4)^4):=by
  have eq:=power (linear η low5) (2^4) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 ·rw[pick112 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h4top52pow0,h5top52pow0,h6top52pow0,h4base52pow1,h5base52pow1,h6base52pow1,h4low5pow2,h5low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick104 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h3top52pow0,h5top52pow0,h6top52pow0,h3base52pow1,h5base52pow1,h6base52pow1,h3low5pow2,h5low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick88 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h3top52pow0,h4top52pow0,h6top52pow0,h3base52pow1,h4base52pow1,h6base52pow1,h3low5pow2,h4low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick100 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h2top52pow0,h5top52pow0,h6top52pow0,h2base52pow1,h5base52pow1,h6base52pow1,h2low5pow2,h5low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick84 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h2top52pow0,h4top52pow0,h6top52pow0,h2base52pow1,h4base52pow1,h6base52pow1,h2low5pow2,h4low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
theorem tile1 (η:BF64 →+* F):
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 112=η (elt 1420109269641760990) ∧
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 104=η (elt 12005945367384949897) ∧
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 88=η (elt 1981125913006896719) ∧
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 100=η (elt 7881385029005910825) ∧
 ((linear η top52)*(linear η base52)^2*(linear η low5)^2).coeff 84=η (elt 17454737284002287384):=by
 have h2top52pow0 : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact coeff_linear η top52 2
 have h3top52pow0 : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact coeff_linear η top52 3
 have h4top52pow0 : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact coeff_linear η top52 4
 have h5top52pow0 : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact coeff_linear η top52 5
 have h6top52pow0 : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact coeff_linear η top52 6
 have h2base52pow1 : ((linear η base52)^2).coeff 4=η ((atIndex base52 1)^2):=by
  have eq:=power (linear η base52) (2^1) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h3base52pow1 : ((linear η base52)^2).coeff 8=η ((atIndex base52 2)^2):=by
  have eq:=power (linear η base52) (2^2) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h4base52pow1 : ((linear η base52)^2).coeff 16=η ((atIndex base52 3)^2):=by
  have eq:=power (linear η base52) (2^3) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h5base52pow1 : ((linear η base52)^2).coeff 32=η ((atIndex base52 4)^2):=by
  have eq:=power (linear η base52) (2^4) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h6base52pow1 : ((linear η base52)^2).coeff 64=η ((atIndex base52 5)^2):=by
  have eq:=power (linear η base52) (2^5) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h2low5pow1 : ((linear η low5)^2).coeff 4=η ((atIndex low5 1)^2):=by
  have eq:=power (linear η low5) (2^1) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h3low5pow1 : ((linear η low5)^2).coeff 8=η ((atIndex low5 2)^2):=by
  have eq:=power (linear η low5) (2^2) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h4low5pow1 : ((linear η low5)^2).coeff 16=η ((atIndex low5 3)^2):=by
  have eq:=power (linear η low5) (2^3) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h5low5pow1 : ((linear η low5)^2).coeff 32=η ((atIndex low5 4)^2):=by
  have eq:=power (linear η low5) (2^4) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h6low5pow1 : ((linear η low5)^2).coeff 64=η ((atIndex low5 5)^2):=by
  have eq:=power (linear η low5) (2^5) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 ·rw[pick112 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h4top52pow0,h5top52pow0,h6top52pow0,h4base52pow1,h5base52pow1,h6base52pow1,h4low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick104 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h3top52pow0,h5top52pow0,h6top52pow0,h3base52pow1,h5base52pow1,h6base52pow1,h3low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick88 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h3top52pow0,h4top52pow0,h6top52pow0,h3base52pow1,h4base52pow1,h6base52pow1,h3low5pow1,h4low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick100 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h2top52pow0,h5top52pow0,h6top52pow0,h2base52pow1,h5base52pow1,h6base52pow1,h2low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick84 (sparse_linear η top52) (show Sparse ((linear η base52)^2) from (sparse_linear η base52).twist 1) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h2top52pow0,h4top52pow0,h6top52pow0,h2base52pow1,h4base52pow1,h6base52pow1,h2low5pow1,h4low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
theorem tile2 (η:BF64 →+* F):
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 112=η (elt 515413194736627773) ∧
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 104=η (elt 14831537734566429823) ∧
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 88=η (elt 8723272026410266924) ∧
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 100=η (elt 13624262735580370923) ∧
 ((linear η top52)*(linear η base52)*(linear η low5)^4).coeff 84=η (elt 2818869037069284184):=by
 have h2top52pow0 : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact coeff_linear η top52 2
 have h3top52pow0 : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact coeff_linear η top52 3
 have h4top52pow0 : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact coeff_linear η top52 4
 have h5top52pow0 : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact coeff_linear η top52 5
 have h6top52pow0 : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact coeff_linear η top52 6
 have h2base52pow0 : ((linear η base52)).coeff 4=η ((atIndex base52 2)):=by
  exact coeff_linear η base52 2
 have h3base52pow0 : ((linear η base52)).coeff 8=η ((atIndex base52 3)):=by
  exact coeff_linear η base52 3
 have h4base52pow0 : ((linear η base52)).coeff 16=η ((atIndex base52 4)):=by
  exact coeff_linear η base52 4
 have h5base52pow0 : ((linear η base52)).coeff 32=η ((atIndex base52 5)):=by
  exact coeff_linear η base52 5
 have h6base52pow0 : ((linear η base52)).coeff 64=η ((atIndex base52 6)):=by
  exact coeff_linear η base52 6
 have h2low5pow2 : ((linear η low5)^4).coeff 4=η ((atIndex low5 0)^4):=by
  have eq:=power (linear η low5) (2^0) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h3low5pow2 : ((linear η low5)^4).coeff 8=η ((atIndex low5 1)^4):=by
  have eq:=power (linear η low5) (2^1) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h4low5pow2 : ((linear η low5)^4).coeff 16=η ((atIndex low5 2)^4):=by
  have eq:=power (linear η low5) (2^2) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h5low5pow2 : ((linear η low5)^4).coeff 32=η ((atIndex low5 3)^4):=by
  have eq:=power (linear η low5) (2^3) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h6low5pow2 : ((linear η low5)^4).coeff 64=η ((atIndex low5 4)^4):=by
  have eq:=power (linear η low5) (2^4) 2
  rw[coeff_linear,←map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 ·rw[pick112 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h4top52pow0,h5top52pow0,h6top52pow0,h4base52pow0,h5base52pow0,h6base52pow0,h4low5pow2,h5low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick104 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h3top52pow0,h5top52pow0,h6top52pow0,h3base52pow0,h5base52pow0,h6base52pow0,h3low5pow2,h5low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick88 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h3top52pow0,h4top52pow0,h6top52pow0,h3base52pow0,h4base52pow0,h6base52pow0,h3low5pow2,h4low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick100 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h2top52pow0,h5top52pow0,h6top52pow0,h2base52pow0,h5base52pow0,h6base52pow0,h2low5pow2,h5low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick84 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^4) from (sparse_linear η low5).twist 2)]
  simp only[h2top52pow0,h4top52pow0,h6top52pow0,h2base52pow0,h4base52pow0,h6base52pow0,h2low5pow2,h4low5pow2,h6low5pow2,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
theorem tile3 (η:BF64 →+* F):
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 112=η (elt 4763782818202653922) ∧
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 104=η (elt 17995450015709424488) ∧
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 88=η (elt 9019956970791471461) ∧
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 100=η (elt 16964235535127383849) ∧
 ((linear η top52)*(linear η base52)*(linear η low5)^2).coeff 84=η (elt 16416434377726970570):=by
 have h2top52pow0 : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact coeff_linear η top52 2
 have h3top52pow0 : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact coeff_linear η top52 3
 have h4top52pow0 : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact coeff_linear η top52 4
 have h5top52pow0 : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact coeff_linear η top52 5
 have h6top52pow0 : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact coeff_linear η top52 6
 have h2base52pow0 : ((linear η base52)).coeff 4=η ((atIndex base52 2)):=by
  exact coeff_linear η base52 2
 have h3base52pow0 : ((linear η base52)).coeff 8=η ((atIndex base52 3)):=by
  exact coeff_linear η base52 3
 have h4base52pow0 : ((linear η base52)).coeff 16=η ((atIndex base52 4)):=by
  exact coeff_linear η base52 4
 have h5base52pow0 : ((linear η base52)).coeff 32=η ((atIndex base52 5)):=by
  exact coeff_linear η base52 5
 have h6base52pow0 : ((linear η base52)).coeff 64=η ((atIndex base52 6)):=by
  exact coeff_linear η base52 6
 have h2low5pow1 : ((linear η low5)^2).coeff 4=η ((atIndex low5 1)^2):=by
  have eq:=power (linear η low5) (2^1) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h3low5pow1 : ((linear η low5)^2).coeff 8=η ((atIndex low5 2)^2):=by
  have eq:=power (linear η low5) (2^2) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h4low5pow1 : ((linear η low5)^2).coeff 16=η ((atIndex low5 3)^2):=by
  have eq:=power (linear η low5) (2^3) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h5low5pow1 : ((linear η low5)^2).coeff 32=η ((atIndex low5 4)^2):=by
  have eq:=power (linear η low5) (2^4) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h6low5pow1 : ((linear η low5)^2).coeff 64=η ((atIndex low5 5)^2):=by
  have eq:=power (linear η low5) (2^5) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 ·rw[pick112 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h4top52pow0,h5top52pow0,h6top52pow0,h4base52pow0,h5base52pow0,h6base52pow0,h4low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick104 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h3top52pow0,h5top52pow0,h6top52pow0,h3base52pow0,h5base52pow0,h6base52pow0,h3low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick88 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h3top52pow0,h4top52pow0,h6top52pow0,h3base52pow0,h4base52pow0,h6base52pow0,h3low5pow1,h4low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick100 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h2top52pow0,h5top52pow0,h6top52pow0,h2base52pow0,h5base52pow0,h6base52pow0,h2low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick84 (sparse_linear η top52) (sparse_linear η base52) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h2top52pow0,h4top52pow0,h6top52pow0,h2base52pow0,h4base52pow0,h6base52pow0,h2low5pow1,h4low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
theorem tile4 (η:BF64 →+* F):
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 112=η (elt 659853487343556307) ∧
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 104=η (elt 12268719832636386239) ∧
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 88=η (elt 7540430999259856312) ∧
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 100=η (elt 16091260822429777432) ∧
 ((linear η top52)*(linear η low5)*(linear η low5)^2).coeff 84=η (elt 17028981701210342382):=by
 have h2top52pow0 : ((linear η top52)).coeff 4=η ((atIndex top52 2)):=by
  exact coeff_linear η top52 2
 have h3top52pow0 : ((linear η top52)).coeff 8=η ((atIndex top52 3)):=by
  exact coeff_linear η top52 3
 have h4top52pow0 : ((linear η top52)).coeff 16=η ((atIndex top52 4)):=by
  exact coeff_linear η top52 4
 have h5top52pow0 : ((linear η top52)).coeff 32=η ((atIndex top52 5)):=by
  exact coeff_linear η top52 5
 have h6top52pow0 : ((linear η top52)).coeff 64=η ((atIndex top52 6)):=by
  exact coeff_linear η top52 6
 have h2low5pow0 : ((linear η low5)).coeff 4=η ((atIndex low5 2)):=by
  exact coeff_linear η low5 2
 have h3low5pow0 : ((linear η low5)).coeff 8=η ((atIndex low5 3)):=by
  exact coeff_linear η low5 3
 have h4low5pow0 : ((linear η low5)).coeff 16=η ((atIndex low5 4)):=by
  exact coeff_linear η low5 4
 have h5low5pow0 : ((linear η low5)).coeff 32=η ((atIndex low5 5)):=by
  exact coeff_linear η low5 5
 have h6low5pow0 : ((linear η low5)).coeff 64=η ((atIndex low5 6)):=by
  exact coeff_linear η low5 6
 have h2low5pow1 : ((linear η low5)^2).coeff 4=η ((atIndex low5 1)^2):=by
  have eq:=power (linear η low5) (2^1) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h3low5pow1 : ((linear η low5)^2).coeff 8=η ((atIndex low5 2)^2):=by
  have eq:=power (linear η low5) (2^2) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h4low5pow1 : ((linear η low5)^2).coeff 16=η ((atIndex low5 3)^2):=by
  have eq:=power (linear η low5) (2^3) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h5low5pow1 : ((linear η low5)^2).coeff 32=η ((atIndex low5 4)^2):=by
  have eq:=power (linear η low5) (2^4) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 have h6low5pow1 : ((linear η low5)^2).coeff 64=η ((atIndex low5 5)^2):=by
  have eq:=power (linear η low5) (2^5) 1
  rw[coeff_linear,←map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 ·rw[pick112 (sparse_linear η top52) (sparse_linear η low5) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h4top52pow0,h5top52pow0,h6top52pow0,h4low5pow0,h5low5pow0,h6low5pow0,h4low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick104 (sparse_linear η top52) (sparse_linear η low5) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h3top52pow0,h5top52pow0,h6top52pow0,h3low5pow0,h5low5pow0,h6low5pow0,h3low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick88 (sparse_linear η top52) (sparse_linear η low5) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h3top52pow0,h4top52pow0,h6top52pow0,h3low5pow0,h4low5pow0,h6low5pow0,h3low5pow1,h4low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick100 (sparse_linear η top52) (sparse_linear η low5) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h2top52pow0,h5top52pow0,h6top52pow0,h2low5pow0,h5low5pow0,h6low5pow0,h2low5pow1,h5low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
 ·rw[pick84 (sparse_linear η top52) (sparse_linear η low5) (show Sparse ((linear η low5)^2) from (sparse_linear η low5).twist 1)]
  simp only[h2top52pow0,h4top52pow0,h6top52pow0,h2low5pow0,h4low5pow0,h6low5pow0,h2low5pow1,h4low5pow1,h6low5pow1,←map_mul,←map_add]
  exact congrArg η (by decide +kernel)
theorem separate65 (η:BF64 →+* F) (x y z u v:F)
 (h0:x*η (elt 12920366921436690840)+y*η (elt 1420109269641760990)+z*η (elt 515413194736627773)+u*η (elt 4763782818202653922)+v*η (elt 659853487343556307)=0)
 (h1:x*η (elt 15065229610042406734)+y*η (elt 12005945367384949897)+z*η (elt 14831537734566429823)+u*η (elt 17995450015709424488)+v*η (elt 12268719832636386239)=0)
 (h2:x*η (elt 18390192833814450996)+y*η (elt 1981125913006896719)+z*η (elt 8723272026410266924)+u*η (elt 9019956970791471461)+v*η (elt 7540430999259856312)=0)
 (h3:x*η (elt 6158588192623893190)+y*η (elt 7881385029005910825)+z*η (elt 13624262735580370923)+u*η (elt 16964235535127383849)+v*η (elt 16091260822429777432)=0)
 (h4:x*η (elt 11145544052601001971)+y*η (elt 17454737284002287384)+z*η (elt 2818869037069284184)+u*η (elt 16416434377726970570)+v*η (elt 17028981701210342382)=0)
 :x=0∧y=0∧z=0∧u=0∧v=0:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·have e0:elt 1554965133710735943*elt 12920366921436690840+elt 8458861944540081488*elt 15065229610042406734+elt 5881402136204488136*elt 18390192833814450996+elt 17571410316902375841*elt 6158588192623893190+elt 6945848019918712185*elt 11145544052601001971=1:=by decide +kernel
  have e1:elt 1554965133710735943*elt 1420109269641760990+elt 8458861944540081488*elt 12005945367384949897+elt 5881402136204488136*elt 1981125913006896719+elt 17571410316902375841*elt 7881385029005910825+elt 6945848019918712185*elt 17454737284002287384=0:=by decide +kernel
  have e2:elt 1554965133710735943*elt 515413194736627773+elt 8458861944540081488*elt 14831537734566429823+elt 5881402136204488136*elt 8723272026410266924+elt 17571410316902375841*elt 13624262735580370923+elt 6945848019918712185*elt 2818869037069284184=0:=by decide +kernel
  have e3:elt 1554965133710735943*elt 4763782818202653922+elt 8458861944540081488*elt 17995450015709424488+elt 5881402136204488136*elt 9019956970791471461+elt 17571410316902375841*elt 16964235535127383849+elt 6945848019918712185*elt 16416434377726970570=0:=by decide +kernel
  have e4:elt 1554965133710735943*elt 659853487343556307+elt 8458861944540081488*elt 12268719832636386239+elt 5881402136204488136*elt 7540430999259856312+elt 17571410316902375841*elt 16091260822429777432+elt 6945848019918712185*elt 17028981701210342382=0:=by decide +kernel
  have g:x*(η (elt 1554965133710735943)*η (elt 12920366921436690840)+η (elt 8458861944540081488)*η (elt 15065229610042406734)+η (elt 5881402136204488136)*η (elt 18390192833814450996)+η (elt 17571410316902375841)*η (elt 6158588192623893190)+η (elt 6945848019918712185)*η (elt 11145544052601001971))+y*(η (elt 1554965133710735943)*η (elt 1420109269641760990)+η (elt 8458861944540081488)*η (elt 12005945367384949897)+η (elt 5881402136204488136)*η (elt 1981125913006896719)+η (elt 17571410316902375841)*η (elt 7881385029005910825)+η (elt 6945848019918712185)*η (elt 17454737284002287384))+z*(η (elt 1554965133710735943)*η (elt 515413194736627773)+η (elt 8458861944540081488)*η (elt 14831537734566429823)+η (elt 5881402136204488136)*η (elt 8723272026410266924)+η (elt 17571410316902375841)*η (elt 13624262735580370923)+η (elt 6945848019918712185)*η (elt 2818869037069284184))+u*(η (elt 1554965133710735943)*η (elt 4763782818202653922)+η (elt 8458861944540081488)*η (elt 17995450015709424488)+η (elt 5881402136204488136)*η (elt 9019956970791471461)+η (elt 17571410316902375841)*η (elt 16964235535127383849)+η (elt 6945848019918712185)*η (elt 16416434377726970570))+v*(η (elt 1554965133710735943)*η (elt 659853487343556307)+η (elt 8458861944540081488)*η (elt 12268719832636386239)+η (elt 5881402136204488136)*η (elt 7540430999259856312)+η (elt 17571410316902375841)*η (elt 16091260822429777432)+η (elt 6945848019918712185)*η (elt 17028981701210342382))=0:=by
   linear_combination η (elt 1554965133710735943) * h0 + η (elt 8458861944540081488) * h1 + η (elt 5881402136204488136) * h2 + η (elt 17571410316902375841) * h3 + η (elt 6945848019918712185) * h4
  simpa only[←map_mul,←map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 ·have e0:elt 3388295610465137521*elt 12920366921436690840+elt 17059476024075683935*elt 15065229610042406734+elt 17379955914906134644*elt 18390192833814450996+elt 949509829992146780*elt 6158588192623893190+elt 16986973306688215796*elt 11145544052601001971=0:=by decide +kernel
  have e1:elt 3388295610465137521*elt 1420109269641760990+elt 17059476024075683935*elt 12005945367384949897+elt 17379955914906134644*elt 1981125913006896719+elt 949509829992146780*elt 7881385029005910825+elt 16986973306688215796*elt 17454737284002287384=1:=by decide +kernel
  have e2:elt 3388295610465137521*elt 515413194736627773+elt 17059476024075683935*elt 14831537734566429823+elt 17379955914906134644*elt 8723272026410266924+elt 949509829992146780*elt 13624262735580370923+elt 16986973306688215796*elt 2818869037069284184=0:=by decide +kernel
  have e3:elt 3388295610465137521*elt 4763782818202653922+elt 17059476024075683935*elt 17995450015709424488+elt 17379955914906134644*elt 9019956970791471461+elt 949509829992146780*elt 16964235535127383849+elt 16986973306688215796*elt 16416434377726970570=0:=by decide +kernel
  have e4:elt 3388295610465137521*elt 659853487343556307+elt 17059476024075683935*elt 12268719832636386239+elt 17379955914906134644*elt 7540430999259856312+elt 949509829992146780*elt 16091260822429777432+elt 16986973306688215796*elt 17028981701210342382=0:=by decide +kernel
  have g:x*(η (elt 3388295610465137521)*η (elt 12920366921436690840)+η (elt 17059476024075683935)*η (elt 15065229610042406734)+η (elt 17379955914906134644)*η (elt 18390192833814450996)+η (elt 949509829992146780)*η (elt 6158588192623893190)+η (elt 16986973306688215796)*η (elt 11145544052601001971))+y*(η (elt 3388295610465137521)*η (elt 1420109269641760990)+η (elt 17059476024075683935)*η (elt 12005945367384949897)+η (elt 17379955914906134644)*η (elt 1981125913006896719)+η (elt 949509829992146780)*η (elt 7881385029005910825)+η (elt 16986973306688215796)*η (elt 17454737284002287384))+z*(η (elt 3388295610465137521)*η (elt 515413194736627773)+η (elt 17059476024075683935)*η (elt 14831537734566429823)+η (elt 17379955914906134644)*η (elt 8723272026410266924)+η (elt 949509829992146780)*η (elt 13624262735580370923)+η (elt 16986973306688215796)*η (elt 2818869037069284184))+u*(η (elt 3388295610465137521)*η (elt 4763782818202653922)+η (elt 17059476024075683935)*η (elt 17995450015709424488)+η (elt 17379955914906134644)*η (elt 9019956970791471461)+η (elt 949509829992146780)*η (elt 16964235535127383849)+η (elt 16986973306688215796)*η (elt 16416434377726970570))+v*(η (elt 3388295610465137521)*η (elt 659853487343556307)+η (elt 17059476024075683935)*η (elt 12268719832636386239)+η (elt 17379955914906134644)*η (elt 7540430999259856312)+η (elt 949509829992146780)*η (elt 16091260822429777432)+η (elt 16986973306688215796)*η (elt 17028981701210342382))=0:=by
   linear_combination η (elt 3388295610465137521) * h0 + η (elt 17059476024075683935) * h1 + η (elt 17379955914906134644) * h2 + η (elt 949509829992146780) * h3 + η (elt 16986973306688215796) * h4
  simpa only[←map_mul,←map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 ·have e0:elt 1849573894586277786*elt 12920366921436690840+elt 5761288494007852954*elt 15065229610042406734+elt 9221783232800191215*elt 18390192833814450996+elt 17921086284476473373*elt 6158588192623893190+elt 3309787793070417890*elt 11145544052601001971=0:=by decide +kernel
  have e1:elt 1849573894586277786*elt 1420109269641760990+elt 5761288494007852954*elt 12005945367384949897+elt 9221783232800191215*elt 1981125913006896719+elt 17921086284476473373*elt 7881385029005910825+elt 3309787793070417890*elt 17454737284002287384=0:=by decide +kernel
  have e2:elt 1849573894586277786*elt 515413194736627773+elt 5761288494007852954*elt 14831537734566429823+elt 9221783232800191215*elt 8723272026410266924+elt 17921086284476473373*elt 13624262735580370923+elt 3309787793070417890*elt 2818869037069284184=1:=by decide +kernel
  have e3:elt 1849573894586277786*elt 4763782818202653922+elt 5761288494007852954*elt 17995450015709424488+elt 9221783232800191215*elt 9019956970791471461+elt 17921086284476473373*elt 16964235535127383849+elt 3309787793070417890*elt 16416434377726970570=0:=by decide +kernel
  have e4:elt 1849573894586277786*elt 659853487343556307+elt 5761288494007852954*elt 12268719832636386239+elt 9221783232800191215*elt 7540430999259856312+elt 17921086284476473373*elt 16091260822429777432+elt 3309787793070417890*elt 17028981701210342382=0:=by decide +kernel
  have g:x*(η (elt 1849573894586277786)*η (elt 12920366921436690840)+η (elt 5761288494007852954)*η (elt 15065229610042406734)+η (elt 9221783232800191215)*η (elt 18390192833814450996)+η (elt 17921086284476473373)*η (elt 6158588192623893190)+η (elt 3309787793070417890)*η (elt 11145544052601001971))+y*(η (elt 1849573894586277786)*η (elt 1420109269641760990)+η (elt 5761288494007852954)*η (elt 12005945367384949897)+η (elt 9221783232800191215)*η (elt 1981125913006896719)+η (elt 17921086284476473373)*η (elt 7881385029005910825)+η (elt 3309787793070417890)*η (elt 17454737284002287384))+z*(η (elt 1849573894586277786)*η (elt 515413194736627773)+η (elt 5761288494007852954)*η (elt 14831537734566429823)+η (elt 9221783232800191215)*η (elt 8723272026410266924)+η (elt 17921086284476473373)*η (elt 13624262735580370923)+η (elt 3309787793070417890)*η (elt 2818869037069284184))+u*(η (elt 1849573894586277786)*η (elt 4763782818202653922)+η (elt 5761288494007852954)*η (elt 17995450015709424488)+η (elt 9221783232800191215)*η (elt 9019956970791471461)+η (elt 17921086284476473373)*η (elt 16964235535127383849)+η (elt 3309787793070417890)*η (elt 16416434377726970570))+v*(η (elt 1849573894586277786)*η (elt 659853487343556307)+η (elt 5761288494007852954)*η (elt 12268719832636386239)+η (elt 9221783232800191215)*η (elt 7540430999259856312)+η (elt 17921086284476473373)*η (elt 16091260822429777432)+η (elt 3309787793070417890)*η (elt 17028981701210342382))=0:=by
   linear_combination η (elt 1849573894586277786) * h0 + η (elt 5761288494007852954) * h1 + η (elt 9221783232800191215) * h2 + η (elt 17921086284476473373) * h3 + η (elt 3309787793070417890) * h4
  simpa only[←map_mul,←map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 ·have e0:elt 4625109544540561307*elt 12920366921436690840+elt 6164222054377514808*elt 15065229610042406734+elt 11036355617437878157*elt 18390192833814450996+elt 7950593869985730685*elt 6158588192623893190+elt 17085007435096102255*elt 11145544052601001971=0:=by decide +kernel
  have e1:elt 4625109544540561307*elt 1420109269641760990+elt 6164222054377514808*elt 12005945367384949897+elt 11036355617437878157*elt 1981125913006896719+elt 7950593869985730685*elt 7881385029005910825+elt 17085007435096102255*elt 17454737284002287384=0:=by decide +kernel
  have e2:elt 4625109544540561307*elt 515413194736627773+elt 6164222054377514808*elt 14831537734566429823+elt 11036355617437878157*elt 8723272026410266924+elt 7950593869985730685*elt 13624262735580370923+elt 17085007435096102255*elt 2818869037069284184=0:=by decide +kernel
  have e3:elt 4625109544540561307*elt 4763782818202653922+elt 6164222054377514808*elt 17995450015709424488+elt 11036355617437878157*elt 9019956970791471461+elt 7950593869985730685*elt 16964235535127383849+elt 17085007435096102255*elt 16416434377726970570=1:=by decide +kernel
  have e4:elt 4625109544540561307*elt 659853487343556307+elt 6164222054377514808*elt 12268719832636386239+elt 11036355617437878157*elt 7540430999259856312+elt 7950593869985730685*elt 16091260822429777432+elt 17085007435096102255*elt 17028981701210342382=0:=by decide +kernel
  have g:x*(η (elt 4625109544540561307)*η (elt 12920366921436690840)+η (elt 6164222054377514808)*η (elt 15065229610042406734)+η (elt 11036355617437878157)*η (elt 18390192833814450996)+η (elt 7950593869985730685)*η (elt 6158588192623893190)+η (elt 17085007435096102255)*η (elt 11145544052601001971))+y*(η (elt 4625109544540561307)*η (elt 1420109269641760990)+η (elt 6164222054377514808)*η (elt 12005945367384949897)+η (elt 11036355617437878157)*η (elt 1981125913006896719)+η (elt 7950593869985730685)*η (elt 7881385029005910825)+η (elt 17085007435096102255)*η (elt 17454737284002287384))+z*(η (elt 4625109544540561307)*η (elt 515413194736627773)+η (elt 6164222054377514808)*η (elt 14831537734566429823)+η (elt 11036355617437878157)*η (elt 8723272026410266924)+η (elt 7950593869985730685)*η (elt 13624262735580370923)+η (elt 17085007435096102255)*η (elt 2818869037069284184))+u*(η (elt 4625109544540561307)*η (elt 4763782818202653922)+η (elt 6164222054377514808)*η (elt 17995450015709424488)+η (elt 11036355617437878157)*η (elt 9019956970791471461)+η (elt 7950593869985730685)*η (elt 16964235535127383849)+η (elt 17085007435096102255)*η (elt 16416434377726970570))+v*(η (elt 4625109544540561307)*η (elt 659853487343556307)+η (elt 6164222054377514808)*η (elt 12268719832636386239)+η (elt 11036355617437878157)*η (elt 7540430999259856312)+η (elt 7950593869985730685)*η (elt 16091260822429777432)+η (elt 17085007435096102255)*η (elt 17028981701210342382))=0:=by
   linear_combination η (elt 4625109544540561307) * h0 + η (elt 6164222054377514808) * h1 + η (elt 11036355617437878157) * h2 + η (elt 7950593869985730685) * h3 + η (elt 17085007435096102255) * h4
  simpa only[←map_mul,←map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 ·have e0:elt 16304860095463546133*elt 12920366921436690840+elt 8347829123372175612*elt 15065229610042406734+elt 5257671627417223303*elt 18390192833814450996+elt 16259354835231556107*elt 6158588192623893190+elt 4352429020051104724*elt 11145544052601001971=0:=by decide +kernel
  have e1:elt 16304860095463546133*elt 1420109269641760990+elt 8347829123372175612*elt 12005945367384949897+elt 5257671627417223303*elt 1981125913006896719+elt 16259354835231556107*elt 7881385029005910825+elt 4352429020051104724*elt 17454737284002287384=0:=by decide +kernel
  have e2:elt 16304860095463546133*elt 515413194736627773+elt 8347829123372175612*elt 14831537734566429823+elt 5257671627417223303*elt 8723272026410266924+elt 16259354835231556107*elt 13624262735580370923+elt 4352429020051104724*elt 2818869037069284184=0:=by decide +kernel
  have e3:elt 16304860095463546133*elt 4763782818202653922+elt 8347829123372175612*elt 17995450015709424488+elt 5257671627417223303*elt 9019956970791471461+elt 16259354835231556107*elt 16964235535127383849+elt 4352429020051104724*elt 16416434377726970570=0:=by decide +kernel
  have e4:elt 16304860095463546133*elt 659853487343556307+elt 8347829123372175612*elt 12268719832636386239+elt 5257671627417223303*elt 7540430999259856312+elt 16259354835231556107*elt 16091260822429777432+elt 4352429020051104724*elt 17028981701210342382=1:=by decide +kernel
  have g:x*(η (elt 16304860095463546133)*η (elt 12920366921436690840)+η (elt 8347829123372175612)*η (elt 15065229610042406734)+η (elt 5257671627417223303)*η (elt 18390192833814450996)+η (elt 16259354835231556107)*η (elt 6158588192623893190)+η (elt 4352429020051104724)*η (elt 11145544052601001971))+y*(η (elt 16304860095463546133)*η (elt 1420109269641760990)+η (elt 8347829123372175612)*η (elt 12005945367384949897)+η (elt 5257671627417223303)*η (elt 1981125913006896719)+η (elt 16259354835231556107)*η (elt 7881385029005910825)+η (elt 4352429020051104724)*η (elt 17454737284002287384))+z*(η (elt 16304860095463546133)*η (elt 515413194736627773)+η (elt 8347829123372175612)*η (elt 14831537734566429823)+η (elt 5257671627417223303)*η (elt 8723272026410266924)+η (elt 16259354835231556107)*η (elt 13624262735580370923)+η (elt 4352429020051104724)*η (elt 2818869037069284184))+u*(η (elt 16304860095463546133)*η (elt 4763782818202653922)+η (elt 8347829123372175612)*η (elt 17995450015709424488)+η (elt 5257671627417223303)*η (elt 9019956970791471461)+η (elt 16259354835231556107)*η (elt 16964235535127383849)+η (elt 4352429020051104724)*η (elt 16416434377726970570))+v*(η (elt 16304860095463546133)*η (elt 659853487343556307)+η (elt 8347829123372175612)*η (elt 12268719832636386239)+η (elt 5257671627417223303)*η (elt 7540430999259856312)+η (elt 16259354835231556107)*η (elt 16091260822429777432)+η (elt 4352429020051104724)*η (elt 17028981701210342382))=0:=by
   linear_combination η (elt 16304860095463546133) * h0 + η (elt 8347829123372175612) * h1 + η (elt 5257671627417223303) * h2 + η (elt 16259354835231556107) * h3 + η (elt 4352429020051104724) * h4
  simpa only[←map_mul,←map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
end UnitJRank65

section UnitJExpand65
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
open Polynomial B6444Field Narrow52
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private def unitBit (x:ℕ):Prop:=x≤4∨x=8∨x=16∨x=32∨x=64
private theorem stepBit {p:F[X]} (hp:Sparse p) {n:ℕ} (h:p.coeff n≠0):
  ∃i j:ℕ,unitBit i ∧ (j=0∨i=0) ∧ n=128*j+i:=by
 by_cases nx:n<128
 ·exact ⟨n,0,by have:=bits hp h nx;unfold unitBit;omega,Or.inl rfl,by omega⟩
 obtain ⟨i,rfl⟩:=hp n (by omega) h
 have a:7≤ i:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp (le_of_not_gt nx)
 obtain ⟨j,hj⟩:=pow_dvd_pow (2:ℕ) a
 exact ⟨0,j,Or.inl (by decide),Or.inr rfl,hj⟩
theorem stepTop {a b:F[X]} {n:ℕ} (h:(a*b^128).coeff n≠0):
  ∃i j:ℕ,i≤a.natDegree ∧ n=128*j+i:=by
 obtain ⟨i,k,e,hi,hk⟩:=factor h
 obtain ⟨j,hj,_⟩:=support_pow b 7 k hk
 norm_num at hj
 exact ⟨i,j,le_natDegree_of_ne_zero hi,by omega⟩
private theorem radix1 {p:F[X]} (hp:Sparse p) {k:ℕ} (nz:(p).coeff k≠0):
  ∃p j:ℕ,unitBit p∧(j=0∨p=0)∧k=128*j+p:=by
 exact stepBit hp nz
private theorem radix2 {p q:F[X]} (hp:Sparse p) (hq:Sparse q) {k:ℕ} (nz:(p*q).coeff k≠0):
  ∃p q j:ℕ,unitBit p∧unitBit q∧(j=0∨p=0∨q=0)∧k=128*j+p+q:=by
 obtain ⟨x,y,e,hx,hy⟩:=factor nz
 obtain ⟨p₀,j,p₁,z₁,ej⟩:=radix1 hp hx
 obtain ⟨q₀,d,q₁,z₂,ed⟩:=stepBit hq hy
 exact ⟨p₀,q₀,j+d,p₁,q₁,by omega,by omega⟩
private theorem radix3 {p q r:F[X]} (hp:Sparse p) (hq:Sparse q) (hr:Sparse r) {k:ℕ} (nz:(p*q*r).coeff k≠0):
  ∃p q r j:ℕ,unitBit p∧unitBit q∧unitBit r∧(j=0∨p=0∨q=0∨r=0)∧k=128*j+p+q+r:=by
 obtain ⟨x,y,e,hx,hy⟩:=factor nz
 obtain ⟨p₀,q₀,j,p₁,q₁,z₁,ej⟩:=radix2 hp hq hx
 obtain ⟨r₀,d,r₁,z₂,ed⟩:=stepBit hr hy
 exact ⟨p₀,q₀,r₀,j+d,p₁,q₁,r₁,by omega,by omega⟩

def Digit (i:ℕ):Prop:= i=112∨i=104∨i=88∨i=100∨i=84

theorem dead2 {a p q:F[X]} (ha:a.natDegree≤3) (hp:Sparse p) (hq:Sparse q)
  (b:F[X]) (m n i:ℕ) (cn:n≤3) (di:Digit i):
 (a*b^128*(p*q)).coeff (n+128*m+i)=0:=by
 by_contra nz
 obtain ⟨x,y,eq,hx,hy⟩:=factor nz
 obtain ⟨u,j,hu,ex⟩:=stepTop hx
 obtain ⟨v,w,d,hv,hw,_,ey⟩:=radix2 hp hq hy
 unfold unitBit at hv hw
 unfold Digit at di
 have hit:j+d=m:=by omega
 omega
theorem dead1 {a p:F[X]} (ha:a.natDegree≤4) (hp:Sparse p)
  (b:F[X]) (m n i:ℕ) (cn:n≤3) (di:Digit i):
 (a*b^128*p).coeff (n+128*m+i)=0:=by
 by_contra nz
 obtain ⟨x,y,eq,hx,hy⟩:=factor nz
 obtain ⟨u,j,hu,ex⟩:=stepTop hx
 obtain ⟨v,d,hv,_,ey⟩:=stepBit hp hy
 unfold unitBit at hv
 unfold Digit at di
 omega
private theorem arithmetic (x y z d u j n m i:ℕ)
 (hx:unitBit x) (hy:unitBit y) (hz:unitBit z) (rest:d=0∨x=0∨y=0∨z=0)
 (di:Digit i) (hu:u≤3) (cn:n≤3) (le:128*j+u≤n+128*m)
 (eq:128*j+u+(128*d+x+y+z)=n+128*m+i):
 128*j+u=n+128*m∧128*d+x+y+z=i:=by
 unfold unitBit at hx hy hz
 unfold Digit at di
 have x1:x≤64:=by clear * - hx;omega
 have y1:y≤64:=by clear * - hy;omega
 have z1:z≤64:=by clear * - hz;omega
 have hit:j+d=m:=by omega
 have top:x+y+z=i:=by
  rcases di with rfl|rfl|rfl|rfl|rfl<;>omega
 have hd:d=0:=by
  rcases rest with h|h|h|h
  ·exact h
  all_goals rcases di with rfl|rfl|rfl|rfl|rfl<;>omega
 omega
theorem extract3 {a p q r:F[X]} (ha:a.natDegree≤3) (hp:Sparse p) (hq:Sparse q) (hr:Sparse r)
  (b:F[X]) (m n i:ℕ) (cn:n≤3) (di:Digit i)
  (le:(a*b^128).natDegree≤n+128*m):
  (a*b^128*(p*q*r)).coeff (n+128*m+i)=(a*b^128).coeff (n+128*m)*(p*q*r).coeff i:=by
 rw[coeff_mul,Finset.sum_eq_single (n+128*m,i)]
 ·rintro ⟨x,y⟩ mem outside
  have eq:x+y=n+128*m+i:=Finset.mem_antidiagonal.mp mem
  by_contra nz
  have hx:(a*b^128).coeff x≠0:=left_ne_zero_of_mul nz
  obtain ⟨u,j,hu,ex⟩:=stepTop hx
  obtain ⟨x0,y0,z0,d,vx,vy,vz,rest,ey⟩:=radix3 hp hq hr (right_ne_zero_of_mul nz:(p*q*r).coeff y≠0)
  have hle: x≤n+128*m:=(le_natDegree_of_ne_zero hx).trans le
  apply outside
  rw[Prod.mk.injEq,ex,ey]
  exact arithmetic _ _ _ _ _ _ _ _ _ vx vy vz rest di (hu.trans ha) cn (ex ▸ hle) (by rw[←ex,←ey];exact eq)
 ·intro h;exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
end EarlierProof

set_option maxHeartbeats 5000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
open Polynomial B6444Field Narrow52
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

/-- The only products with three distinct binary digits in their support.
All other products occupy at most two digits at these offsets. -/
def obstruction (a b c d f g h y l:F[X]):Prop:=
 (a*h+d)*(y*(a^128*l^2+b^128*l+c^128)+(d^128*l^2+f^128*l+g^128))^2+(b*h+f)*(y*(a^128*l^2+b^128*l+c^128)+(d^128*l^2+f^128*l+g^128))*(a^128*l^2+b^128*l+c^128)+(c*h+g)*(a^128*l^2+b^128*l+c^128)^2=0
variable {a b c d f g h y l:F[X]}
theorem folded65 (eq:obstruction a b c d f g h y l):
    (a*(a^2)^128)*(h*y^2*l^4)+
    (a*(b^2)^128)*(h*y^2*l^2)+
    (b*(a^2)^128)*(h*y*l^4)+
    (b*(b^2)^128)*(h*y*l^2)+
    (b*(a*f+b*d)^128)*(h*l*l^2)+
    (a*(c^2)^128)*(h*y^2)+
    (d*(a^2)^128)*(y^2*l^4)+
    (d*(b^2)^128)*(y^2*l^2)+
    (d*(c^2)^128)*(y^2*1)+
    (b*(c^2)^128)*(h*y)+
    (f*(a^2)^128)*(y*l^4)+
    (f*(b^2)^128)*(y*l^2)+
    (f*(c^2)^128)*(y*1)+
    (c*(a^2)^128)*(h*l^4)+
    (c*(b^2)^128)*(h*l^2)+
    (c*(c^2)^128)*(h*1)+
    (g*(a^2)^128)*(l^4)+
    (g*(b^2)^128)*(l^2)+
    (g*(c^2)^128)*(1)+
    (a*(d^2)^128)*(h*l^4)+
    (a*(f^2)^128)*(h*l^2)+
    (a*(g^2)^128)*(h*1)+
    (d*(d^2)^128)*(l^4*1)+
    (d*(f^2)^128)*(l^2*1)+
    (d*(g^2)^128)*(1*1)+
    (b*(a*d)^128)*(h*l^4)+
    (b*(a*g)^128)*(h*l^2)+
    (b*(b*f)^128)*(h*l^2)+
    (b*(b*g)^128)*(h*l)+
    (b*(c*d)^128)*(h*l^2)+
    (b*(c*f)^128)*(h*l)+
    (b*(c*g)^128)*(h*1)+
    (f*(a*d)^128)*(l^4*1)+
    (f*(a*g)^128)*(l^2*1)+
    (f*(b*f)^128)*(l^2*1)+
    (f*(b*g)^128)*(l*1)+
    (f*(c*d)^128)*(l^2*1)+
    (f*(c*f)^128)*(l*1)+
    (f*(c*g)^128)*(1*1)+
    (f*(a*f+b*d)^128)*(l*l^2)=0:=by
 unfold obstruction at eq
 rw[CharTwo.add_sq,mul_pow,CharTwo.add_sq,CharTwo.add_sq,CharTwo.add_sq,CharTwo.add_sq] at eq
 have z:(a*f+b*d)^128=(a*f)^128+(b*d)^128:=add_pow_char_pow _ _ 2 7
 rw[z]
 linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) eq
theorem read65
 (ha:a.natDegree≤3)
 (hb:b.natDegree≤3)
 (hc:c.natDegree≤3)
 (hd:d.natDegree≤3)
 (hf:f.natDegree≤3)
 (hg:g.natDegree≤4) (sh:Sparse h) (sy:Sparse y) (sl:Sparse l)
 (eq:obstruction a b c d f g h y l)
 (m n i:ℕ) (cn:n≤3) (di:Digit i)
 (l0:(a*(a^2)^128).natDegree≤n+128*m)
 (l1:(a*(b^2)^128).natDegree≤n+128*m)
 (l2:(b*(a^2)^128).natDegree≤n+128*m)
 (l3:(b*(b^2)^128).natDegree≤n+128*m)
 (l4:(b*(a*f+b*d)^128).natDegree≤n+128*m)
 : (a*(a^2)^128).coeff (n+128*m)*(h*y^2*l^4).coeff i+
    (a*(b^2)^128).coeff (n+128*m)*(h*y^2*l^2).coeff i+
    (b*(a^2)^128).coeff (n+128*m)*(h*y*l^4).coeff i+
    (b*(b^2)^128).coeff (n+128*m)*(h*y*l^2).coeff i+
    (b*(a*f+b*d)^128).coeff (n+128*m)*(h*l*l^2).coeff i=0:=by
 have one:Sparse (1:F[X]):=sparse_small (by simp)
 have yy:Sparse (y^2):=sy.twist 1
 have ll:Sparse (l^2):=sl.twist 1
 have ll4:Sparse (l^4):=sl.twist 2
 have g0:=congrArg (fun u:F[X]=>u.coeff (n+128*m+i)) (folded65 eq)
 simp only[coeff_add,
  coeff_zero,
  extract3 ha sh yy ll4 (a^2) m n i cn di l0,
  extract3 ha sh yy ll (b^2) m n i cn di l1,
  extract3 hb sh sy ll4 (a^2) m n i cn di l2,
  extract3 hb sh sy ll (b^2) m n i cn di l3,
  extract3 hb sh sl ll (a*f+b*d) m n i cn di l4,
  dead2 ha sh yy (c^2) m n i cn di,
  dead2 hd yy ll4 (a^2) m n i cn di,
  dead2 hd yy ll (b^2) m n i cn di,
  dead2 hd yy one (c^2) m n i cn di,
  dead2 hb sh sy (c^2) m n i cn di,
  dead2 hf sy ll4 (a^2) m n i cn di,
  dead2 hf sy ll (b^2) m n i cn di,
  dead2 hf sy one (c^2) m n i cn di,
  dead2 hc sh ll4 (a^2) m n i cn di,
  dead2 hc sh ll (b^2) m n i cn di,
  dead2 hc sh one (c^2) m n i cn di,
  dead1 hg ll4 (a^2) m n i cn di,
  dead1 hg ll (b^2) m n i cn di,
  dead1 hg one (c^2) m n i cn di,
  dead2 ha sh ll4 (d^2) m n i cn di,
  dead2 ha sh ll (f^2) m n i cn di,
  dead2 ha sh one (g^2) m n i cn di,
  dead2 hd ll4 one (d^2) m n i cn di,
  dead2 hd ll one (f^2) m n i cn di,
  dead2 hd one one (g^2) m n i cn di,
  dead2 hb sh ll4 (a*d) m n i cn di,
  dead2 hb sh ll (a*g) m n i cn di,
  dead2 hb sh ll (b*f) m n i cn di,
  dead2 hb sh sl (b*g) m n i cn di,
  dead2 hb sh ll (c*d) m n i cn di,
  dead2 hb sh sl (c*f) m n i cn di,
  dead2 hb sh one (c*g) m n i cn di,
  dead2 hf ll4 one (a*d) m n i cn di,
  dead2 hf ll one (a*g) m n i cn di,
  dead2 hf ll one (b*f) m n i cn di,
  dead2 hf sl one (b*g) m n i cn di,
  dead2 hf ll one (c*d) m n i cn di,
  dead2 hf sl one (c*f) m n i cn di,
  dead2 hf one one (c*g) m n i cn di,
  dead2 hf sl ll (a*f+b*d) m n i cn di,add_zero] at g0
 exact g0
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
end UnitJExpand65

section UnitJQuart65
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
open Polynomial B6444Field Narrow52
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem shape {a:F[X]} (ha:a.natDegree≤3) (b:F[X]):
    ∃ m n:ℕ,n≤3 ∧ (a*b^128).natDegree=n+128*m:=by
 by_cases hz:a*b^128=0
 ·exact ⟨0,0,by decide, by simp [hz]⟩
 obtain ⟨ax,bx⟩:=mul_ne_zero_iff.mp hz
 exact ⟨b.natDegree,a.natDegree,ha,by rw[natDegree_mul ax bx,natDegree_pow]⟩

theorem reject65 (η:BF64 →+* F) {a b c d f g:F[X]}
 (ha:a.natDegree≤3) (hb:b.natDegree≤3) (hc:c.natDegree≤3)
 (hd:d.natDegree≤3) (hf:f.natDegree≤3) (hg:g.natDegree≤4) (nz:a≠0∨b≠0)
 (eq:obstruction a b c d f g (linear η top52) (linear η base52) (linear η low5)): False:=by
 let S:Finset F[X]:={a*(a^2)^128,a*(b^2)^128,b*(a^2)^128,b*(b^2)^128,b*(a*f+b*d)^128}
 have ne:(S.erase 0).Nonempty:=by
  rcases nz with z|z
  ·exact ⟨_,Finset.mem_erase.mpr ⟨mul_ne_zero z (pow_ne_zero 128 (pow_ne_zero 2 z)),by simp [S]⟩⟩
  ·exact ⟨_,Finset.mem_erase.mpr ⟨mul_ne_zero z (pow_ne_zero 128 (pow_ne_zero 2 z)),by simp [S]⟩⟩
 obtain ⟨w,mem,top⟩:=Finset.exists_max_image (S.erase 0) natDegree ne
 obtain ⟨nz',inside⟩:=Finset.mem_erase.mp mem
 have cap:∀ p∈S,p.natDegree≤w.natDegree:=by
  intro p h
  by_cases z:p=0
  ·simp[z]
  exact top p (Finset.mem_erase.mpr ⟨z,h⟩)
 simp only [S,Finset.mem_insert,Finset.mem_singleton] at inside
 obtain ⟨m,n,cn,en⟩:∃m n:ℕ,n≤3 ∧ w.natDegree=n+128*m:=by
  rcases inside with rfl|rfl|rfl|rfl|rfl
  ·exact shape ha _
  ·exact shape ha _
  ·exact shape hb _
  ·exact shape hb _
  ·exact shape hb _
 rw[en] at cap
 have row := fun i (hi:Digit i) => read65 ha hb hc hd hf hg (sparse_linear η top52)
  (sparse_linear η base52) (sparse_linear η low5) eq m n i cn hi
  (cap _ (by simp [S])) (cap _ (by simp [S])) (cap _ (by simp [S])) (cap _ (by simp [S])) (cap _ (by simp [S]))
 obtain ⟨p00,p01,p02,p03,p04⟩:=tile0 η
 obtain ⟨p10,p11,p12,p13,p14⟩:=tile1 η
 obtain ⟨p20,p21,p22,p23,p24⟩:=tile2 η
 obtain ⟨p30,p31,p32,p33,p34⟩:=tile3 η
 obtain ⟨p40,p41,p42,p43,p44⟩:=tile4 η
 have q0:=row 112 (by unfold Digit;decide)
 rw[p00,p10,p20,p30,p40] at q0
 have q1:=row 104 (by unfold Digit;decide)
 rw[p01,p11,p21,p31,p41] at q1
 have q2:=row 88 (by unfold Digit;decide)
 rw[p02,p12,p22,p32,p42] at q2
 have q3:=row 100 (by unfold Digit;decide)
 rw[p03,p13,p23,p33,p43] at q3
 have q4:=row 84 (by unfold Digit;decide)
 rw[p04,p14,p24,p34,p44] at q4
 obtain ⟨z0,z1,z2,z3,z4⟩:=separate65 η _ _ _ _ _ q0 q1 q2 q3 q4
 apply leadingCoeff_ne_zero.mpr nz'
 change w.coeff w.natDegree=0
 rw[en]
 rcases inside with rfl|rfl|rfl|rfl|rfl
 ·exact z0
 ·exact z1
 ·exact z2
 ·exact z3
 ·exact z4
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
end EarlierProof

set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
open Polynomial B6444Field Narrow52
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

def form65 (a b c x y:F[X]):F[X]:=a*x^2+b*x*y+c*y^2
private theorem small65 {x y a r:F[X]} (cp:IsCoprime y x)
 (dy:1200<y.natDegree) (da:a.natDegree≤1200) (k:ℕ) (e:a*x^k+r*y=0):
 a=0∧r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(cp.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans da)
 have ny:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact ⟨z,(mul_eq_zero.mp e).resolve_right ny⟩

private theorem clear65 {a b c d f x y:F[X]} (cp:IsCoprime y x)
 (dy:1200<y.natDegree)
 (da:a.natDegree≤1200) (db:b.natDegree≤1200) (dc:c.natDegree≤1200)
 (dd:d.natDegree≤1200) (df:f.natDegree≤1200)
 (eq:a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+f*y^4=0):
 a=0∧b=0∧c=0∧d=0∧f=0:=by
 obtain ⟨za,z⟩:=small65 (r:=b*x^3+c*x^2*y+d*x*y^2+f*y^3) cp dy da 4 (by linear_combination eq)
 obtain ⟨zb,z⟩:=small65 (r:=c*x^2+d*x*y+f*y^2) cp dy db 3 (by linear_combination z)
 obtain ⟨zc,z⟩:=small65 (r:=d*x+f*y) cp dy dc 2 (by linear_combination z)
 obtain ⟨zd,zf⟩:=small65 (r:=f) cp dy dd 1 (by linear_combination z)
 exact ⟨za,zb,zc,zd,zf⟩

theorem specialize65 {A B C₀ D E G a b c d f g x y:F[X]} (cp:IsCoprime y x)
 (top:1200<max x.natDegree y.natDegree)
 (dA:A.natDegree≤600)
 (dB:B.natDegree≤600)
 (dC₀:C₀.natDegree≤600)
 (dD:D.natDegree≤600)
 (dE:E.natDegree≤600)
 (dG:G.natDegree≤600)
 (da:a.natDegree≤600)
 (db:b.natDegree≤600)
 (dc:c.natDegree≤600)
 (dd:d.natDegree≤600)
 (df:f.natDegree≤600)
 (dg:g.natDegree≤600)
 (eq:form65 A B C₀ x y*form65 d f g x y=form65 D E G x y*form65 a b c x y) (l:F[X]):
 form65 A B C₀ l 1*form65 d f g l 1=form65 D E G l 1*form65 a b c l 1:=by
 unfold form65 at *
 let q0:=(A*d)-(D*a)
 have h0:q0.natDegree≤1200:=by
  unfold q0
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dA dd))
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dD da))
 let q1:=(A*f+B*d)-(D*b+E*a)
 have h1:q1.natDegree≤1200:=by
  unfold q1
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA df)) (natDegree_mul_le.trans (Nat.add_le_add dB dd))))
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD db)) (natDegree_mul_le.trans (Nat.add_le_add dE da))))
 let q2:=(A*g+B*f+C₀*d)-(D*c+E*b+G*a)
 have h2:q2.natDegree≤1200:=by
  unfold q2
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA dg)) (natDegree_mul_le.trans (Nat.add_le_add dB df)))) (natDegree_mul_le.trans (Nat.add_le_add dC₀ dd))))
  ·exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD dc)) (natDegree_mul_le.trans (Nat.add_le_add dE db)))) (natDegree_mul_le.trans (Nat.add_le_add dG da))))
 let q3:=(B*g+C₀*f)-(E*c+G*b)
 have h3:q3.natDegree≤1200:=by
  unfold q3
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB dg)) (natDegree_mul_le.trans (Nat.add_le_add dC₀ df))))
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dE dc)) (natDegree_mul_le.trans (Nat.add_le_add dG db))))
 let q4:=(C₀*g)-(G*c)
 have h4:q4.natDegree≤1200:=by
  unfold q4
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dC₀ dg))
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dG dc))
 have z:q0=0∧q1=0∧q2=0∧q3=0∧q4=0:=by
  rcases lt_max_iff.mp top with u|u
  ·obtain ⟨z4,z3,z2,z1,z0⟩:=clear65 cp.symm u h4 h3 h2 h1 h0 (by
    unfold q0 q1 q2 q3 q4
    linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4⟩
  apply clear65 cp u h0 h1 h2 h3 h4
  unfold q0 q1 q2 q3 q4
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4⟩:=z
 unfold q0 at z0
 unfold q1 at z1
 unfold q2 at z2
 unfold q3 at z3
 unfold q4 at z4
 linear_combination l^4*z0+l^3*z1+l^2*z2+l*z3+z4
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
end UnitJQuart65
end Batch68JQuart65

section Batch68TLongCaps68
set_option linter.all false

section UnitTSourceMin67
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open B6444Field
local notation "emb" => (algebraMap BF64 K)
theorem source_at_zero67 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
 ord x (ext (planeMap (A.secondG B)))=0 →
 (squarePolarAllowance D x=1 ∨ alphaThreeCredit D x=1) →
 ord x (ext (A.terminalY B))=0:=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 rw[atSite.site_values.2.1,atSite.site_values.2.2]
 intro g0 h
 have hk:kind.isNode=1:=by
  clear * - h
  cases kind <;> norm_num [TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at *
 have hh:=pr.originY1 hk
 change (data.pointNumbers x m).secondNumerator=0 at g0
 rw[g0,if_neg (by decide)] at hh
 exact hh
/-- Even at a deeper level, truncate the two powers at level 9.
The two summands in the locator have distinct top degrees modulo 2048. -/
theorem source_lower9_67 (input:NativeInputs A r) (j:ℕ) (hj:9≤j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) :
  1024≤yDegree (terminalCoordinates A B r):=by
 let JJ:=J^(2^(j-9))
 let ee:=e^(2^(j-9))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.secondG B=JJ^(2^9):=by
  dsimp only[JJ]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact gPow
 have ed:B.den=ee^(2^9):=by
  dsimp only[ee]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact dPow
 have num:2^9*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 obtain ⟨S,a,f,dy,_,_⟩:=B6444Jet.prepare A B 9 JJ ee jj ne gd ed num ∅ low9 high9 1024
  (by decide) (linear_degree emb low9 10 degreeCheck67low9.1 degreeCheck67low9.2) split9
 change S.U.natDegree=(alphaY (C A.eta) B.num B.den).natDegree at dy
 have top:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
 have low:1024≤(alphaY (C A.eta) B.num B.den).natDegree:=by omega
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 exact_mod_cast low
/-- Even at a deeper level, truncate the two powers at level 10.
The two summands in the locator have distinct top degrees modulo 4096. -/
theorem source_lower10_67 (input:NativeInputs A r) (j:ℕ) (hj:10≤j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) :
  2048≤yDegree (terminalCoordinates A B r):=by
 let JJ:=J^(2^(j-10))
 let ee:=e^(2^(j-10))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.secondG B=JJ^(2^10):=by
  dsimp only[JJ]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact gPow
 have ed:B.den=ee^(2^10):=by
  dsimp only[ee]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact dPow
 have num:2^10*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 obtain ⟨S,a,f,dy,_,_⟩:=B6444Jet.prepare A B 10 JJ ee jj ne gd ed num ∅ low10 high10 512
  (by decide) (linear_degree emb low10 11 (by decide) (by decide +kernel)) split10
 change S.U.natDegree=(alphaY (C A.eta) B.num B.den).natDegree at dy
 have top:S.U.natDegree=max (4096*S.e.natDegree+2048) (4096*a.natDegree):=f.top
 have low:2048≤(alphaY (C A.eta) B.num B.den).natDegree:=by omega
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 exact_mod_cast low
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTSourceMin67

section UnitTLongCaps68
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open B6444Field
local notation "emb" => (algebraMap BF64 K)
theorem cut8_68 (input:NativeInputs A r) (j:ℕ) (hj:8≤j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (S:Finset L) :
  let y:=yDegree (terminalCoordinates A B r)
  let mass:ℚ:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
  (512≤y ∧ y≤2048 ∧ 2*mass≤y) ∨ 2560≤y:=by
 let JJ:=J^(2^(j-8))
 let ee:=e^(2^(j-8))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.secondG B=JJ^(2^8):=by
  dsimp only[JJ]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact gPow
 have ed:B.den=ee^(2^8):=by
  dsimp only[ee]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact dPow
 have num:2^8*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 let yd:ℤ:=(alphaY (C A.eta) B.num B.den).natDegree
 let M:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
 have bound:=(B6444Jet.caps A B 8 JJ ee jj ne gd ed num S).level256 (by decide)
 dsimp only
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 rcases bound with ⟨a,_,b⟩|⟨a,_,b⟩|⟨a,_,b⟩|⟨a,b⟩|⟨a,_,_⟩|a
 ·left; clear * - a b; norm_cast; omega
 ·left; clear * - a b; norm_cast; omega
 ·left; clear * - a b; norm_cast; omega
 ·left; clear * - a b; norm_cast; omega
 ·right; exact_mod_cast a.ge
 ·right; clear * - a; norm_cast;omega
theorem cut9_68 (input:NativeInputs A r) (j:ℕ) (hj:9≤j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (S:Finset L) :
  let y:=yDegree (terminalCoordinates A B r)
  let mass:ℚ:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
  (1024≤y ∧ mass≤1) ∨ 2048≤y:=by
 let JJ:=J^(2^(j-9))
 let ee:=e^(2^(j-9))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.secondG B=JJ^(2^9):=by
  dsimp only[JJ]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact gPow
 have ed:B.den=ee^(2^9):=by
  dsimp only[ee]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact dPow
 have num:2^9*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 let yd:ℤ:=(alphaY (C A.eta) B.num B.den).natDegree
 let M:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
 have bound:=(B6444Jet.caps A B 9 JJ ee jj ne gd ed num S).level512 (by decide)
 dsimp only
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 rcases bound with ⟨a,_,b⟩|⟨a,_,_⟩|a
 ·left; exact_mod_cast (And.intro a.ge b)
 ·right; exact_mod_cast a.ge
 ·right; clear * - a; norm_cast;omega
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTLongCaps68
end Batch68TLongCaps68
