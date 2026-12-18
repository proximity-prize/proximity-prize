import ProximityPrize.SubmissionBinaryLower.JMass48
set_option Elab.async false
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
def base52:List BF64:=[elt 14420655465752952238,elt 4710471732561905925,elt 10831700162888645672,elt 12520946048692256141,elt 6499741950313146293,elt 3163616784797158899,elt 8108592117424070881]
def top52:List BF64:=[elt 5350820038331330747,elt 8613978429838502255,elt 14261670969345297925,elt 12254737762656960975,elt 10182419844843396460,elt 17961042017278059423,elt 17727181491632236913,elt 1]
theorem split (η:BF64 →+* F) [CharP F 2]:
  linear η high5=linear η base52+(linear η top52)^128:=by
 have h:high5=plus base52 (shift 7 top52):=by decide +kernel
 rw [show (128:ℕ)=2^7 by decide,linear_shift,h]
 unfold linear
 rw [lplus]
def BitForm (f:F[X]):Prop:= Sparse f ∧ f.natDegree≤128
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
 interval_cases i <;> decide
private theorem factor {p q:F[X]} {m:ℕ} (h:(p*q).coeff m≠0):
  ∃ i j:ℕ,i+j=m ∧ p.coeff i≠0 ∧ q.coeff j≠0:=by
 rw [coeff_mul] at h
 obtain ⟨⟨i,j⟩,mem,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 exact ⟨i,j,Finset.mem_antidiagonal.mp mem,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
private theorem pair {p q:F[X]} (hp:BitForm p) (hq:BitForm q)
  (i j:ℕ) (ij:i=16∧j=32 ∨ i=16∧j=64 ∨ i=32∧j=64):
  (p*q).coeff (i+j)=p.coeff i*q.coeff j+p.coeff j*q.coeff i:=by
 let s:Finset (ℕ×ℕ):={(i,j),(j,i)}
 have sub:s⊆Finset.antidiagonal (i+j):=by
  intro z mem
  simp only [s,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl <;> apply Finset.mem_antidiagonal.mpr <;> dsimp only;omega
 rw [coeff_mul,←Finset.sum_subset sub]
 ·simp [s,show i≠j by omega]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=i+j:=Finset.mem_antidiagonal.mp mem
 simp only [s,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 have := bits hp (left_ne_zero_of_mul ne : p.coeff u≠0)
 have := bits hq (right_ne_zero_of_mul ne : q.coeff v≠0)
 omega
private theorem triple {p q r:F[X]} (hp:BitForm p) (hq:BitForm q) (hr:BitForm r):
  (p*q*r).coeff 112=
   (p.coeff 16*q.coeff 32+p.coeff 32*q.coeff 16)*r.coeff 64+
   ((p.coeff 16*q.coeff 64+p.coeff 64*q.coeff 16)*r.coeff 32+
   (p.coeff 32*q.coeff 64+p.coeff 64*q.coeff 32)*r.coeff 16):=by
 let s:Finset (ℕ×ℕ):={(48,64),(80,32),(96,16)}
 have sub:s⊆Finset.antidiagonal 112:=by
  intro z mem
  simp only [s,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl <;> apply Finset.mem_antidiagonal.mpr <;> decide
 rw [coeff_mul,←Finset.sum_subset sub]
 ·have a:(p*q).coeff 48=_:=pair hp hq 16 32 (by decide)
  have b:(p*q).coeff 80=_:=pair hp hq 16 64 (by decide)
  have c:(p*q).coeff 96=_:=pair hp hq 32 64 (by decide)
  simp [s,a,b,c]
 rintro ⟨u,v⟩ mem outside
 have eq:u+v=112:=Finset.mem_antidiagonal.mp mem
 simp only [s,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra ne
 obtain ⟨i,j,e,hi,hj⟩:=factor (left_ne_zero_of_mul ne : (p*q).coeff u≠0)
 have bi:=bits hp hi
 have bj:=bits hq hj
 have bv:=bits hr (right_ne_zero_of_mul ne : r.coeff v≠0)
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
 rw [triple (topBits η) (baseBits η) (lowBits η),
  show (16:ℕ)=2^4 by decide,show (32:ℕ)=2^5 by decide,show (64:ℕ)=2^6 by decide]
 simp only [coeff_linear,←map_mul,←map_add]
 exact (map_ne_zero η).mpr (show minor top52 base52 low5≠0 by decide +kernel)
variable [CharP F 2]
private theorem tiny {a b:F[X]} (ha:a.natDegree≤4) {j:ℕ}
  (nz:(a*b^128).coeff j≠0):∃ k:ℕ,128*k≤j ∧ j≤128*k+4:=by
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
 rcases li with rfl|rfl <;> omega
private theorem liveTriple {a p q r:F[X]} (ha:a.natDegree≤4) (an:a≠0)
  (hp:BitForm p) (hq:BitForm q) (hr:BitForm r) (nz:(p*q*r).coeff 112≠0):
  (a*a^128*(p*q*r)).coeff (129*a.natDegree+112)≠0:=by
 have dn:(a*a^128).natDegree=129*a.natDegree:=by
  rw [natDegree_mul an (pow_ne_zero _ an),natDegree_pow]
  omega
 rw [coeff_mul,Finset.sum_eq_single (129*a.natDegree,112)]
 ·exact mul_ne_zero (show (a*a^128).coeff (129*a.natDegree)≠0 by rw [←dn];exact leadingCoeff_ne_zero.mpr (mul_ne_zero an (pow_ne_zero _ an))) nz
 ·rintro ⟨j,k⟩ mem outside
  have e:j+k=129*a.natDegree+112:=Finset.mem_antidiagonal.mp mem
  by_contra h
  obtain ⟨i,lo,hi⟩:=tiny ha (left_ne_zero_of_mul h : (a*a^128).coeff j≠0)
  obtain ⟨u,v,huv,hu,hv⟩:=factor (right_ne_zero_of_mul h : (p*q*r).coeff k≠0)
  obtain ⟨x,y,hxy,hx,hy⟩:=factor hu
  have bx:=bits hp hx
  have by':=bits hq hy
  have bv:=bits hr hv
  have bj:i≤a.natDegree:=by omega
  have bq:x+y+v≤384:=by omega
  have li:i=a.natDegree∨i+1=a.natDegree∨i+2=a.natDegree:=by omega
  apply outside
  rw [Prod.mk.injEq]
  rcases li with hi|hi|hi <;> omega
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
 simp only [coeff_add,zeroPair ha hp hq b _ ha,zeroPair hc hq hr a _ ha,
  zeroPair hc hq one b _ ha,zeroPair hb hp hr a _ ha,zeroPair hb hp one b _ ha,
  zeroPair hd hr one a _ ha,zeroPair hd one one b _ ha,zeroPair ha hp hr c _ ha,
  zeroPair ha hp one d _ ha,zeroPair hc hr one c _ ha,zeroPair hc one one d _ ha,add_zero] at z
 exact liveTriple ha an hp hq hr nz z
/-- The second coefficient can also lead. Multiplying by q*r leaves only one
  term with three distinct binary places in its exponents. -/
theorem incompatible53 {b c d p q r:F[X]}
  (hb:b.natDegree≤4) (hc:c.natDegree≤4) (hd:d.natDegree≤4)
  (bn:b≠0) (hp:BitForm p) (hq:BitForm q) (hr:BitForm r) (nz:(p*q*r).coeff 112≠0)
  (dq:q.natDegree≤64) (dr:r.natDegree≤64)
  (eq:(c*q+(b*p+d))*b^128=c*(c^128*r+d^128)):False:=by
 have q2:BitForm (q^2):=⟨hq.1.twist 1,by rw [natDegree_pow];omega⟩
 have r2:BitForm (r^2):=⟨hr.1.twist 1,by rw [natDegree_pow];omega⟩
 have e:b*b^128*(p*q*r)+c*b^128*(q^2*r)+d*b^128*(q*r)=
   c*c^128*(q*r^2)+c*d^128*(q*r):=by
  linear_combination q*r*eq
 have z:=congrArg (fun f:F[X]=>f.coeff (129*b.natDegree+112)) e
 simp only [coeff_add,zeroPair hc q2 hr b _ hb,zeroPair hd hq hr b _ hb,
  zeroPair hc hq r2 c _ hb,zeroPair hc hq hr d _ hb,add_zero] at z
 exact liveTriple hb bn hp hq hr nz z
end Narrow52
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
