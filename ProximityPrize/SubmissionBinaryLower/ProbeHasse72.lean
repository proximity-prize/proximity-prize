import ProximityPrize.SubmissionBinaryLower.ProbeSpecial72
import ProximityPrize.SubmissionBinaryLower.WallLaw67
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ucw ufC
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
theorem jh6 {J e m q:F[X]} (hs:Sparse m) (hz:m.coeff 0=0)
 (eq:J=m*e+q) (bound:e.natDegree<=q.natDegree) (i:ℕ):
 (hasseD i J e).natDegree<=e.natDegree+q.natDegree:=by
 have sm:∀n:ℕ,(m^4).coeff n≠0->∃j,n=2^j:=by
  intro n nz
  by_cases nn:n=0
  ·subst n
   obtain ⟨u,hu,h⟩:=uiL m 2 0 nz
   rw[show u=0 by norm_num at hu;omega,hz] at h
   contradiction
  exact (hs.twist 2) n (by omega) nz
 have le:4*(2^0*e.natDegree)<=(q^4).natDegree:=by rw[natDegree_pow];omega
 have pow:J^4=m^4*e^4+q^4:=by
  rw[eq,show 4=2^2 by decide,add_pow_char_pow _ _ 2,mul_pow]
 have v:=K0l _ J e _ 0 i sm pow le
 rw[natDegree_pow] at v
 omega
theorem kmq {s b:ℕ} {a:F} (f:Frame S 256 8192 h l p)
 (sp:Sparse h) (hz:h.coeff 0=0) (pow:s=16\/s=32)
 (pos:1<=b) (lo:(p+C a*(Polynomial.X^s*S.e)).natDegree<=S.e.natDegree+b)
 (i:ℕ): (hasseD i S.J S.e).natDegree<=2*S.e.natDegree+b:=by
 let m:=h+C a*Polynomial.X^s
 let q:=p+C a*(Polynomial.X^s*S.e)
 have sm:Sparse m:=by
  apply sp.add
  intro n _ nz
  by_cases g:n=s
  ·rw[g];rcases pow with rfl|rfl;exact ⟨4,rfl⟩;exact ⟨5,rfl⟩
  simp[coeff_C_mul,coeff_X_pow,g] at nz
 have mz:m.coeff 0=0:=by
  rw[show m=h+_ from rfl,coeff_add,coeff_C_mul,coeff_X_pow,if_neg (by omega),hz,mul_zero,add_zero]
 have eq:S.J=m*S.e+q:=by
  unfold m q
  rw[f.ej]
  linear_combination -CharTwo.add_self_eq_zero (C a*(Polynomial.X^s*S.e))
 by_cases v:S.e.natDegree<=q.natDegree
 ·have hh:=jh6 sm mz eq v i
  change q.natDegree<=S.e.natDegree+b at lo
  omega
 let M:=m+Polynomial.X
 let Q:=q+Polynomial.X*S.e
 have qd:Q.natDegree=1+S.e.natDegree:=by
  have v1:(Polynomial.X*S.e).natDegree=1+S.e.natDegree:=by rw[natDegree_mul X_ne_zero f.en,natDegree_X]
  unfold Q
  rw[natDegree_add_eq_right_of_natDegree_lt (by omega),v1]
 have MM:Sparse M:=sm.add (u1C (by rw[natDegree_X];decide))
 have MZ:M.coeff 0=0:=by simp[M,coeff_add,mz]
 have eq':S.J=M*S.e+Q:=by
  unfold M Q
  rw[eq]
  linear_combination -CharTwo.add_self_eq_zero (Polynomial.X*S.e)
 have hh:=jh6 MM MZ eq' (by omega) i
 omega
end ProximityPrize.SubmissionBinaryLower.ucG.umB
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open ucw uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def jeY:List BF64:=[elt 0x48a4047e46666636,elt 0x40fa328e0d10357d,elt 0xac63674d30af6f77,elt 0x482481b30ee0b8be,elt 0x158cebefcd56f2e1,elt 0x820d3cfae28d6502,elt 0xf16f304adbd8eee6]
def jfd:List BF64:=[elt 0x35eb009bb15cd628,elt 0xc92a8f3e624973a6,elt 0xd40c48a5f069cd80,elt 0x3efee0b3b7fb7ae7,elt 0xe35f7a38629cc671,elt 0x97710ad2013cec11,elt 0xfaefaad0fce17d8]
theorem jgy:(mix (low5.take 7) jeY).take 7=[1,0,0,0,0,0,0]:=by decide +kernel
theorem jg1:(mix (high5.take 7) jeY).take 7=jfd:=by decide +kernel
variable {R:Type} [CommRing R] [CharP R 2]
theorem jgz (ι:BF64 →+* R) (xs:List BF64) (y:R) (nil:y^128=0):
 (leval ι xs y)^128=0:=by
 induction xs generalizing y with
 | nil=>simp[leval]
 | cons c cs ih=>
  rw[leval,show 128=2^7 by decide,add_pow_char_pow,show (2:ℕ)^7=128 by decide,mul_pow,nil,
    ih (y^2) (by rw[←pow_mul,mul_comm,pow_mul,nil,zero_pow (by decide)])]
  simp
theorem jgF (ι:BF64 →+* R) (y:R) (nil:y^128=0):
 leval ι low5 (leval ι jeY y)=y/\
 leval ι high5 (leval ι jeY y)=leval ι jfd y:=by
 have step (s:List BF64):leval ι s (leval ι jeY y)=leval ι ((mix (s.take 7) jeY).take 7) y:=by
  rw[kUi ι s 7 _ (jgz ι _ _ nil),←mix_val]
  exact kUi _ _ _ _ nil
 rw[step,step high5,jgy,jg1]
 simp [leval]
def jfr:Fin 3->BF64:=![elt 0x4358bba06362c8b,elt 0x12bb490ad6b16bc5,elt 0x35990f2b7fb0185d]
def jfg:Fin 5->BF64:=![elt 0xcf5523bced730c52,elt 0xcaa09d800f2ed009,elt 0x398656008aaf3349,elt 0x5f5b2767945181,elt 0x38bec1131148d636]
def jfO:Fin 5->Fin 5->BF64:=![![elt 0x8d7e3f4ae24f817e,elt 0x4336e78038cedf95,elt 0x8b51d1565175ba8e,elt 0x2bc4a1789bd9d879,elt 0x46243e85ce1a4be6],![elt 0x59766688509cb43a,elt 0x3391891f7140cb10,elt 0xeced3f6ea0671a48,elt 0xd5fba22446ebf700,elt 0x7c5b3d02869a7057],![elt 0xd78faf1d04258629,elt 0xb5f3c00596b264af,elt 0xdcf5958428aac403,elt 0xd50d30c5cb591268,elt 0x99472bc68d25227a],![elt 0x2a13fa9bbc458649,elt 0x4622a31bb9f9dc4,elt 0x2db72157adc5e9,elt 0x137748c2d8543ec0,elt 0xf0827444ebb9d6b4],![elt 0xe2bcde66adea1016,elt 0xfeefaecb87538807,elt 0x474f5c3ad267edf8,elt 0x2b3943db770ba9bf,elt 0xbef2dd6a0b50b69f]]
def jfs (i:Fin 5):Fin 5->BF64:=
 ![YKN jfd (i.val+2),YKN (shift 1 jfd) (i.val+2),
  YKN jeY (i.val+2),YKN (shift 1 jeY) (i.val+2),YKN (shift 2 jeY) (i.val+2)]
def jfR (i:Fin 5):BF64:=YKN (shift 3 jeY) (i.val+2)
private theorem a8:∀i j:Fin 5,(∑k,jfO i k*jfs k j)=(if j=i then 1 else 0):=by decide +kernel
private theorem aC:∀i:Fin 5,(∑k,jfO i k*jfR k)= -jfg i:=by decide +kernel
private theorem a7:jfg 0 ≠ 0/\jfg 0*jfr 0=jfg 2/\
 jfg 0*jfr 1+jfg 1*(jfr 0)^2=jfg 3/\
 jfg 0*jfr 2+jfg 1*(jfr 1)^2=jfg 4/\
 jfg 1*(jfr 2)^2≠1:=by decide +kernel
private theorem al (η:BF64 →+* F) (v:Fin 5->F) (e:F)
 (allRows:∀i:Fin 5,(∑j,v j*η (jfs i j))+e*η (jfR i)=0) (i:Fin 5):
 v i=e*η (jfg i):=by
 have total:(∑k,η (jfO i k)*((∑j,v j*η (jfs k j))+e*η (jfR k)))=0:=by
  simp only[allRows,mul_zero,Finset.sum_const_zero]
 simp only[mul_add,Finset.sum_add_distrib,Finset.mul_sum] at total
 rw[Finset.sum_comm] at total
 simp_rw [mul_left_comm (η (jfO i _)),←map_mul,←Finset.mul_sum,←map_sum,a8,aC] at total
 apply sub_eq_zero.mp
 simpa [sub_eq_add_neg] using total
private theorem am (η:BF64 →+* F) (c u v w x y:F) (ne:c≠0\/u≠0\/v≠0\/w≠0)
 (h:∀i:Fin 5,x*(c*η (YKN jfd (i.val+2))+u*η (YKN jeY (i.val+2))+
      v*η (YKN (shift 1 jeY) (i.val+2))+w*η (YKN (shift 2 jeY) (i.val+2)))+
     y*(c^2*η (YKN (shift 1 jfd) (i.val+2))+u^2*η (YKN (shift 1 jeY) (i.val+2))+
      v^2*η (YKN (shift 2 jeY) (i.val+2))+w^2*η (YKN (shift 3 jeY) (i.val+2)))=0):
 x=0/\y=0:=by
 let e:=y*w^2
 let V:Fin 5->F:=![x*c,y*c^2,x*u,x*v+y*u^2,x*w+y*v^2]
 have sol:=al η V e (by
  intro i
  simp [Fin.sum_univ_succ,jfs,V,e,jfR]
  linear_combination h i)
 have p:x*c=e*η (jfg 0):=sol 0
 have q:y*c^2=e*η (jfg 1):=sol 1
 have l:x*u=e*η (jfg 2):=sol 2
 have m:x*v+y*u^2=e*η (jfg 3):=sol 3
 have n:x*w+y*v^2=e*η (jfg 4):=sol 4
 obtain ⟨an,r0,r1,r2,r3⟩:=a7
 have an':η (jfg 0)≠0:=(map_ne_zero_iff η η.injective).mpr an
 have ez:e=0:=by
  by_contra en
  have xn:x≠0:=left_ne_zero_of_mul (p.trans_ne (mul_ne_zero en an'))
  have a:u=c*η (jfr 0):=by
   apply mul_left_cancel₀ xn
   rw[←mul_assoc,p,mul_assoc,←map_mul,r0,l]
  have b:v=c*η (jfr 1):=by
   rw[a,mul_pow,←mul_assoc y,q,←r1,map_add,map_mul,map_mul,map_pow] at m
   apply mul_left_cancel₀ xn
   rw[←mul_assoc,p]
   linear_combination m
  have d:w=c*η (jfr 2):=by
   rw[b,mul_pow,←mul_assoc y,q,←r2,map_add,map_mul,map_mul,map_pow] at n
   apply mul_left_cancel₀ xn
   rw[←mul_assoc,p]
   linear_combination n
  have a1:e*η (jfg 1*(jfr 2)^2)=e*η 1:=by
   rw[map_one,mul_one,map_mul,map_pow,←mul_assoc,←q,mul_assoc,←mul_pow,←d]
  exact r3 (η.injective (mul_left_cancel₀ en a1))
 have t:y*w^2=0:=ez
 rw[ez,zero_mul] at p q l m n
 rcases ne with c0|u0|v0|w0
 ·exact ⟨(mul_eq_zero.mp p).resolve_right c0,(mul_eq_zero.mp q).resolve_right (pow_ne_zero _ c0)⟩
 ·have hx:=(mul_eq_zero.mp l).resolve_right u0
  rw[hx,zero_mul,zero_add] at m
  exact ⟨hx,(mul_eq_zero.mp m).resolve_right (pow_ne_zero _ u0)⟩
 ·by_cases u0:u=0
  ·rw[u0,zero_pow (by decide),mul_zero,add_zero] at m
   have hx:=(mul_eq_zero.mp m).resolve_right v0
   rw[hx,zero_mul,zero_add] at n
   exact ⟨hx,(mul_eq_zero.mp n).resolve_right (pow_ne_zero _ v0)⟩
  have hx:=(mul_eq_zero.mp l).resolve_right u0
  rw[hx,zero_mul,zero_add] at m
  exact ⟨hx,(mul_eq_zero.mp m).resolve_right (pow_ne_zero _ u0)⟩
 have hy:=(mul_eq_zero.mp t).resolve_right (pow_ne_zero _ w0)
 rw[hy,zero_mul,add_zero] at n
 exact ⟨(mul_eq_zero.mp n).resolve_right w0,hy⟩
def km7 (c u v l:F) (rh rz:F[X]):F[X]:=C c*rh+C u*rz+C v*rz^2+C l*rz^4
theorem jh3 (η:BF64 →+* F) (c u v l a b:F) (w:Ix->F)
 (dv:(Polynomial.X:F[X])^128∣∑i,C (w i)*shape (km7 c u v l (linear η high5) Polynomial.X) (linear η low5) a b i):
 (Polynomial.X:F[X])^128∣∑i,C (w i)*shape (km7 c u v l (linear η jfd) (linear η jeY)) Polynomial.X a b i:=by
 let I:=Ideal.span ({((Polynomial.X:F[X])^128)}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 let z:F →+* A:=q.comp C
 rw[← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with hs|ht
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=ht
 letI:CharP A 2:=charP_of_injective_ringHom z.injective 2
 let y:=q Polynomial.X
 let τ:=z.comp η
 let x:=leval τ jeY y
 have ny:y^128=0:=by
  unfold y
  rw[←map_pow];exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have nx:x^128=0:=by
  exact jgz _ _ _ ny
 let ρ:=eval₂RingHom z x
 have lo:ρ (linear η low5)=q Polynomial.X:=by
  rw[show ρ (linear η low5)=(linear η low5).eval₂ z x from rfl,u0T]
  exact (jgF τ _ ny).1
 have hi:ρ (linear η high5)=q (linear η jfd):=by
  have ph:eval₂RingHom z y=q:=by ext <;> simp[z,y]
  conv => rhs;rw[←ph]
  simp only[ρ,coe_eval₂RingHom,u0T]
  exact (jgF τ _ ny).2
 have xx:ρ Polynomial.X=q (linear η jeY):=by
  have ph:eval₂RingHom z y=q:=by ext <;> simp[z,y]
  conv => rhs;rw[←ph]
  simp only[ρ,coe_eval₂RingHom,eval₂_X,u0T];rfl
 have cc (a:F):ρ (C a)=q (C a):=by simp[ρ,z]
 obtain ⟨g,hg⟩:=dv
 have s:=congrArg ρ hg
 rw[map_mul,map_pow,show ρ Polynomial.X=x by simp[ρ],nx,zero_mul] at s
 simpa only [shape,km7,map_add,xx,map_sum,map_mul,map_sub,map_pow,lo,hi,cc] using s
theorem jgG (η:BF64 →+* F) (xs:List BF64) (n:ℕ) (hn:2<=n/\n<=6)
 (j t:Fin 4) (ht:t.val<=j.val): (linear η xs).coeff (2^n+j.val-t.val)=
  if t=j then η (YKN xs n) else 0:=by
 split
 ·subst t
  rw[Nat.add_sub_cancel,uek]
 by_contra ne
 obtain ⟨k,hk⟩:=usv η xs _ ne
 have low:2^2<=(2:ℕ)^n:=Nat.pow_le_pow_right (by decide) hn.1
 rcases le_or_gt k n with le|gt
 ·have:(2:ℕ)^k<=2^n:=Nat.pow_le_pow_right (by decide) le
  omega
 ·have:(2:ℕ)^(n+1)<=2^k:=Nat.pow_le_pow_right (by decide) gt
  rw[pow_succ] at this
  omega
theorem jh7 (η:BF64 →+* F) (c u v l a b:F) (w:Ix->F) (n:ℕ) (hn:2<=n/\n<=6)
 (j:Fin 4) (an:a≠0) (van:∀t:Fin 4,j.val<t.val->w (1,t)=0/\w (2,t)=0)
 (dv:(Polynomial.X:F[X])^128∣∑i,C (w i)*shape (km7 c u v l (linear η jfd) (linear η jeY)) Polynomial.X a b i):
 w (1,j)*(c*η (YKN jfd n)+u*η (YKN jeY n)+
      v*η (YKN (shift 1 jeY) n)+l*η (YKN (shift 2 jeY) n))+
     w (2,j)*(c^2*η (YKN (shift 1 jfd) n)+u^2*η (YKN (shift 1 jeY) n)+
      v^2*η (YKN (shift 2 jeY) n)+l^2*η (YKN (shift 3 jeY) n))=0:=by
 let m:=2^n+j.val
 have z:=X_pow_dvd_iff.mp dv m (by unfold m;have lo:2^2<=(2:ℕ)^n:=Nat.pow_le_pow_right (by decide) hn.1;have hi:(2:ℕ)^n<=2^6:=Nat.pow_le_pow_right (by decide) hn.2;omega)
 have big (t:Fin 4):t.val<m:=by unfold m;have lo:2^2<=(2:ℕ)^n:=Nat.pow_le_pow_right (by decide) hn.1;have hi:(2:ℕ)^n<=2^6:=Nat.pow_le_pow_right (by decide) hn.2;omega
 let W (t:Fin 4):=(∑i:Fin 3,C (w (i,t))*shape (km7 c u v l (linear η jfd) (linear η jeY)) Polynomial.X a b (i,t))
 have one (t:Fin 4): (W t).coeff m=if t=j then
    a^2*(w (1,j)*(c*η (YKN jfd n)+u*η (YKN jeY n)+
      v*η (YKN (shift 1 jeY) n)+l*η (YKN (shift 2 jeY) n))+
     w (2,j)*(c^2*η (YKN (shift 1 jfd) n)+u^2*η (YKN (shift 1 jeY) n)+
      v^2*η (YKN (shift 2 jeY) n)+l^2*η (YKN (shift 3 jeY) n))) else 0:=by
  have tt:m-t.val≠0:=by have:=big t;omega
  simp only[W,Fin.sum_univ_three,shape,Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 from rfl,
   Nat.sub_zero,show 2-1=1 by decide,show 2-2=0 by decide,pow_zero,pow_one,mul_one,one_mul,
   sub_pow_char,mul_pow,←map_pow C,
   coeff_add,coeff_C_mul,coeff_mul_X_pow',if_pos (big t).le,coeff_sub,coeff_C,if_neg tt]
  rcases le_or_gt t.val j.val with le|gt
  ·simp only [km7,add_pow_char,mul_pow,←map_pow C,←pow_mul,show 4*2=8 by decide,show 2*2=4 by decide]
   simp only [
    show (linear η jfd)^2=linear η (shift 1 jfd) from ujc η 1 jfd,
    show (linear η jeY)^2=linear η (shift 1 jeY) from ujc η 1 jeY,
    show (linear η jeY)^4=linear η (shift 2 jeY) from ujc η 2 jeY,
    show (linear η jeY)^8=linear η (shift 3 jeY) from ujc η 3 jeY,
    show 4*2=8 by decide,show 2*2=4 by decide,coeff_add,coeff_C_mul,m,jgG η _ _ hn j t le]
   split <;> subst_vars <;> ring
  ·have nh:t≠j:=by omega
   simp only [if_neg nh,(van t gt).1,(van t gt).2,zero_mul,mul_zero,add_zero]
 rw[Fintype.sum_prod_type,Finset.sum_comm] at z
 change (∑t:Fin 4,W t).coeff m=0 at z
 rw[finsetSum_coeff] at z
 simp_rw[one] at z
 simp only[Finset.sum_ite_eq',Finset.mem_univ,if_true] at z
 exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ an)
theorem km9 (η:BF64 →+* F) (c u v l:F) (ne:c≠0\/u≠0\/v≠0\/l≠0) (a b:F) (an:a≠0):
 Test 128 (shape (km7 c u v l (linear η high5) Polynomial.X) (linear η low5) a b):=by
 intro w dv
 have z:=jh3 η c u v l a b w dv
 have aux (j:Fin 4) (van:∀t:Fin 4,j.val<t.val->w (1,t)=0/\w (2,t)=0):w (1,j)=0/\w (2,j)=0:=
  am η c u v l _ _ ne (fun i=>jh7 η c u v l a b w (i.val+2) (by omega) j an van z)
 have sol (j:Fin 4):w (1,j)=0/\w (2,j)=0:=by
  suffices ∀k:ℕ,∀j:Fin 4,4<=j.val+k->w (1,j)=0/\w (2,j)=0 from this 4 j (by omega)
  intro k
  induction k with
  | zero=>intro j hj;omega
  | succ k ih=>intro j hj;exact aux j (fun t ht=>ih t (by omega))
 rintro ⟨i,j⟩
 fin_cases i
 ·have cj:=X_pow_dvd_iff.mp z j.val (by omega)
  have van1 (t:Fin 4):w (1,t)=0:=(sol t).1
  have van2 (t:Fin 4):w (2,t)=0:=(sol t).2
  rw[Fintype.sum_prod_type,Fin.sum_univ_three] at cj
  simp only [van1,van2,map_zero,zero_mul,Finset.sum_const_zero,add_zero,shape,Fin.val_zero,
    Nat.sub_zero,pow_zero,mul_one,←map_pow C,finsetSum_coeff,coeff_C_mul,coeff_X_pow] at cj
  simp only [Fin.val_inj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at cj
  exact (mul_eq_zero.mp cj).resolve_right (pow_ne_zero _ an)
 ·exact (sol j).1
 ·exact (sol j).2
private theorem ai:∀n:Fin 204,¬8∣n.val →
 (¬2∣n.val.choose 1)\/(¬2∣n.val.choose 2)\/(¬2∣n.val.choose 4):=by decide +kernel
private theorem ao:∀n:Fin 204,2∣n.val.choose 3\/ ¬2∣n.val.choose 1:=by decide +kernel
def klC (q:F[X]):F[X][X]:=step q-here q
theorem jfj (q:F[X]) (j k:ℕ) (hk:0<k):
 ((klC q).coeff j).coeff k=((j+k).choose k:F)*q.coeff (j+k):=by
 unfold klC step here
 rw[←taylor_apply,coeff_sub,taylor_coeff,hasseDeriv_map,eval_map,eval₂_C_X,
  coeff_map,coeff_sub,coeff_C,if_neg (by omega),sub_zero,hasseDeriv_coeff,
  Nat.add_comm k j,Nat.choose_symm_of_eq_add (rfl:j+k=j+k)]
private theorem ap (q:F[X]) (qs:q.natDegree<204) (qh:¬8∣q.natDegree):
 q.natDegree<=(klC q).natDegree+4:=by
 have aux (k:ℕ) (hk:0<k) (mn:k<=4) (e:¬2∣q.natDegree.choose k):q.natDegree<=(klC q).natDegree+4:=by
  by_contra! h
  have z:=coeff_eq_zero_of_natDegree_lt (p:=klC q) (n:=q.natDegree-k) (by omega)
  have r:=jfj q (q.natDegree-k) k hk
  rw[z,coeff_zero,Nat.sub_add_cancel (by omega),coeff_natDegree] at r
  exact (mul_ne_zero (mt (CharP.cast_eq_zero_iff F 2 _).mp e)
    (leadingCoeff_ne_zero.mpr (by intro e;rw[e,natDegree_zero] at h;omega))) r.symm
 rcases ai ⟨_,qs⟩ qh with h|h|h
 ·exact aux 1 (by decide) (by decide) h
 ·exact aux 2 (by decide) (by decide) h
 ·exact aux 4 (by decide) (by decide) h
private theorem aj (q:F[X]) (qs:q.natDegree<204) (qh:¬8∣q.natDegree) (k:ℕ)
 (a:k≠1) (b:k≠2) (d:k≠4):((klC q).leadingCoeff).coeff k=0:=by
 let j:=(klC q).natDegree
 change ((klC q).coeff j).coeff k=0
 by_cases h:k=0
 ·subst k
  unfold klC step here
  rw[←taylor_apply,coeff_sub,taylor_coeff,hasseDeriv_map,eval_map,eval₂_C_X,coeff_map,coeff_sub,
     hasseDeriv_coeff,Nat.zero_add,Nat.choose_self,Nat.cast_one,one_mul,coeff_C_zero,sub_self]
 rw[jfj _ _ _ (by omega)]
 by_cases hi:q.natDegree<j+k
 ·rw[coeff_eq_zero_of_natDegree_lt hi,mul_zero]
 have ub:=ap q qs qh
 change q.natDegree<=j+4 at ub
 have eq:k=3:=by omega
 subst k
 rcases ao ⟨j+3,by omega⟩ with even|odd
 ·rw[(CharP.cast_eq_zero_iff F 2 _).mpr even,zero_mul]
 have nn:(((j+3).choose 1):F)≠0:=mt (CharP.cast_eq_zero_iff F 2 _).mp odd
 have r:=jfj q (j+2) 1 (by decide)
 rw[coeff_eq_zero_of_natDegree_lt (p:=klC q) (show (klC q).natDegree<j+2 by unfold j;omega),coeff_zero] at r
 have zz:q.coeff (j+3)=0:=(mul_eq_zero.mp r.symm).resolve_left nn
 rw[zz,mul_zero]
theorem kmk (q h:F[X]) (qs:q.natDegree<204) (qh:¬8∣q.natDegree):
 ∃c u v l:F,(c≠0\/u≠0\/v≠0\/l≠0)/\
  (C h+klC q).coeff (klC q).natDegree=km7 c u v l h Polynomial.X:=by
 let f:=(klC q).leadingCoeff
 let j:=(klC q).natDegree
 have sum:f= C (f.coeff 1)*Polynomial.X+C (f.coeff 2)*Polynomial.X^2+C (f.coeff 4)*Polynomial.X^4:=by
  ext k
  simp only [coeff_add,coeff_C_mul,coeff_X,coeff_X_pow]
  by_cases a:k=1
  ·subst k;norm_num
  by_cases b:k=2
  ·subst k;norm_num
  by_cases d:k=4
  ·subst k;norm_num
  rw[if_neg (Ne.symm a),if_neg b,if_neg d,aj q qs qh k a b d]
  ring
 refine ⟨if j=0 then 1 else 0,f.coeff 1,f.coeff 2,f.coeff 4,?_,?_⟩
 ·by_cases hj:j=0
  ·left;simp[hj]
  by_contra! n
  rw[n.2.1,n.2.2.1,n.2.2.2,map_zero,zero_mul,zero_mul,zero_mul,add_zero,add_zero] at sum
  exact hj (by unfold j;rw[leadingCoeff_eq_zero.mp sum,natDegree_zero])
 ·rw[coeff_add,coeff_C,coeff_natDegree]
  change (if j=0 then h else 0)+f=_
  unfold km7
  split <;> simp only[map_zero,map_one,zero_mul,one_mul,zero_add,add_assoc] <;> linear_combination sum
variable {S:Source F} {D P B:ℕ} {h l p:F[X]}
theorem km8 (f:Frame S P D h l p) (hd:h.natDegree=D)
 (q rem:F[X]) (div:S.e*q+rem=p) (remdeg:rem.natDegree<=S.e.natDegree) (qd:q.natDegree<=D)
 (rank:∀a b:F,a≠0->Test P (shape ((C h+klC q).coeff (klC q).natDegree) l a b)) (k r:ℕ)
 (cheap:2*(S.e.natDegree+q.natDegree)+k<=B) (pos:0<r) (low:r<=P)
 (high:2*D+3*S.U.natDegree+k<(B+1)*r)
 (count:(2*(S.e.natDegree+q.natDegree)+k+1)*r<12*(k+1)):Cut S B:=by
 by_contra no
 let j:=(klC q).natDegree
 let c:=S.e.natDegree+j
 let v:=S.e^S.ℓ
 let pad:=(Polynomial.X:F[X])^j
 let t:=here S.e*(C h+klC q)-here rem
 let e:=here S.e*step pad
 let W (i:Ix):F[X][X]:=e^(2-i.1.val)*t^i.1.val*C (l^i.2.val)
 let T (i:Ix):F[X]:=pad^(2-i.1.val)*(h+q)^i.1.val*(S.U^i.2.val*v^(3-i.2.val))
 have jd:j<=q.natDegree:=(natDegree_sub_le _ _).trans (max_le (step_deg _) (here_deg _))
 have padD:pad.natDegree=j:=natDegree_X_pow _
 have pd:(step pad).natDegree<=j:=(step_deg pad).trans padD.le
 have ad:(C h+klC q).natDegree<=j:=natDegree_add_le_of_degree_le (by simp) le_rfl
 have td:t.natDegree<=c:=by
  apply (natDegree_sub_le _ _).trans
  exact max_le (natDegree_mul_le.trans (Nat.add_le_add (here_deg _) ad))
   ((here_deg _).trans (remdeg.trans (Nat.le_add_right _ _)))
 have ed:e.natDegree<=c:=natDegree_mul_le.trans (Nat.add_le_add (here_deg _) pd)
 have small:c<=S.e.natDegree+q.natDegree:=Nat.add_le_add_left jd _
 have sum2 (i:Ix):(2-i.1.val)*c+i.1.val*c=2*c:=by
  rw[←add_mul,Nat.sub_add_cancel (by omega)]
 apply via (c:=2*c) no W T (2*D+3*S.U.natDegree) 2 (3*S.ℓ) _ _ _ _ (by omega) pos
    (by rw[f.len];exact low) high (by simp only [Ix,Fintype.card_prod,Fintype.card_fin];exact lt_of_le_of_lt (Nat.mul_le_mul_right r (by omega)) count)
 ·intro i
  refine (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  rw[natDegree_pow,natDegree_pow,←sum2 i]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ed) (Nat.mul_le_mul_left _ td)
 ·intro i
  have vd:v.natDegree<=S.U.natDegree:=by
   unfold v
   rw[natDegree_pow,f.len,f.top];omega
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_mul_le.trans ?_))
  ·have hd':(h+q).natDegree<=D:=natDegree_add_le_of_degree_le hd.le qd
   refine natDegree_mul_le.trans ?_
   rw[natDegree_pow,natDegree_pow (h+q),padD]
   refine (Nat.add_le_add (Nat.mul_le_mul_left _ (jd.trans qd)) (Nat.mul_le_mul_left _ hd')).trans ?_
   rw[←add_mul,Nat.sub_add_cancel (by omega)]
  rw[natDegree_pow,natDegree_pow]
  refine (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ vd)).trans ?_
  rw[←add_mul,Nat.add_sub_of_le (by omega)]
 ·intro R _ _ σ x y nil hj hu he i
  have ej:(S.e.eval₂ σ x)*((eval₂RingHom σ (x+y)) (h+q))=see σ x y t:=by
   rw[f.ej,←div,eval₂_add,eval₂_mul,eval₂_add,eval₂_mul] at hj
   rw[map_add,coe_eval₂RingHom,f.high R σ x y]
   unfold t klC
   rw[map_sub,map_mul,see_here,map_add,see_eval,map_sub,see_step,see_here,see_here]
   linear_combination hj
  obtain ⟨j,hj'⟩:=f.pow
  have np:=nil
  rw[f.len,hj'] at np
  have ev:(eval₂RingHom σ (x+y)) v=(S.e.eval₂ σ x)^S.ℓ:=by
   unfold v
   rw[map_pow,f.len,hj',coe_eval₂RingHom,step_pow σ x y j np]
  have eu:(eval₂RingHom σ (x+y)) S.U=(S.e.eval₂ σ x)^S.ℓ*l.eval₂ σ y:=by
   rw[f.eu,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.len,hj'] at hu
   rw[f.eu,map_add,map_mul,map_pow,map_pow,f.len,hj']
   simp only[coe_eval₂RingHom,step_pow σ x y j np,f.low R σ x y]
   linear_combination hu
  unfold T W e
  rw[map_mul,map_mul,map_pow,map_pow,map_mul,map_pow,map_pow,map_pow,ev,eu,map_mul,map_mul,map_pow,map_pow,
    map_mul,see_here,see_step,see_eval,eval₂_pow,←ej]
  have te:(S.e.eval₂ σ x)^(2-i.1.val)*(S.e.eval₂ σ x)^i.1.val=(S.e.eval₂ σ x)^2:=by
   rw[←pow_add,Nat.sub_add_cancel (by omega)]
  have tu:((S.e.eval₂ σ x)^S.ℓ)^i.2.val*((S.e.eval₂ σ x)^S.ℓ)^(3-i.2.val)=(S.e.eval₂ σ x)^(3*S.ℓ):=by
   rw[←pow_add,Nat.add_sub_of_le (by omega),pow_mul']
  simp only[mul_pow,coe_eval₂RingHom,eval₂_pow]
  rw[←te,←tu]
  ring
 ·rw[f.len]
  have ec:e.coeff c=C S.e.leadingCoeff:=by
   unfold e c
   rw[coeff_mul_add_eq_of_natDegree_le (here_deg _) pd]
   unfold step here pad
   rw[show map C ((Polynomial.X:F[X])^j)=(Polynomial.X:F[X][X])^j by simp,pow_comp,X_comp,coeff_X_add_C_pow]
   simp[coeff_map]
  have tc:t.coeff c=C S.e.leadingCoeff*((C h+klC q).coeff j)-C (rem.coeff c):=by
   unfold t c
   rw[coeff_sub,coeff_mul_add_eq_of_natDegree_le (here_deg _) ad]
   simp[here,coeff_map]
  have top:(fun i:Ix=>(W i).coeff (2*c))=shape ((C h+klC q).coeff j) l S.e.leadingCoeff (rem.coeff c):=by
   funext i
   unfold W shape
   rw[coeff_mul_C,←sum2 i,coeff_mul_add_eq_of_natDegree_le
    (natDegree_pow_le_of_le _ ed) (natDegree_pow_le_of_le _ td),
    coeff_pow_of_natDegree_le ed,coeff_pow_of_natDegree_le td]
   rw[ec,tc]
  rw[top]
  exact rank _ _ (leadingCoeff_ne_zero.mpr f.en)
theorem kml (f:Frame S 128 16384 h l p) (hd:h.natDegree=16384)
 (s c:ℕ) (pd:p.natDegree=S.e.natDegree+s) (sp:0<s) (cc:p.natDegree<=c):
 Axis S 1 0 c 0 16384/\Axis S 0 128 0 (128*S.e.natDegree) (128*s):=by
 obtain ⟨a,b⟩:=f.u4e hd (by decide) c (by omega)
 have hn:h≠0:=fun hz=>by rw[hz,natDegree_zero] at hd;omega
 have tt:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 exact ⟨⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨h,hn,hd,b⟩⟩,
  (f.axes rfl (T:=128*s) (c:=S.e.natDegree+c) (by omega) (by omega)).2⟩
open ufC
variable {S:Source F} {D P B:ℕ} {h l p:F[X]}
theorem kmm (f:Frame S P D h l p) (sp:Sparse h) (hz:h.coeff 0=0)
 (q rem:F[X]) (div:S.e*q+rem=p) (rd:rem.natDegree<=S.e.natDegree) (i:ℕ):
 (hasseD i S.J S.e).natDegree<=2*S.e.natDegree+(klC q).natDegree:=by
 have hd (k:ℕ) (hk:1<=k):(hasseDeriv k (h+q)).natDegree<=(klC q).natDegree:=by
  have mh:(hasseDeriv k h).natDegree<=0:=u2G h
   (fun n hn=>sp n (Nat.pos_of_ne_zero (fun e=>hn (e.symm ▸ hz))) hn) k hk
  rw[map_add]
  apply natDegree_add_le_of_degree_le (mh.trans (Nat.zero_le _))
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have t:=jfj q j k hk
  rw[coeff_eq_zero_of_natDegree_lt hj,coeff_zero] at t
  rw[hasseDeriv_coeff,←t]
 have hj:S.J=(h+q)*S.e+rem:=by rw[f.ej,←div];ring
 have e:=uAAy (h+q) S.J S.e rem 0 i (by simpa using hj)
 simp only [pow_zero,pow_one,mul_one] at e
 rw[e]
 have nd:=natDegree_hasseDeriv_le i S.e
 have nr:=natDegree_hasseDeriv_le i rem
 refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
   (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))) ?_
 have sm:(∑k ∈ Finset.Icc 1 i,hasseDeriv k (h+q)*(hasseDeriv (i-k) S.e)).natDegree<=
   (klC q).natDegree+S.e.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact natDegree_mul_le.trans (Nat.add_le_add (hd k (Finset.mem_Icc.mp hk).1) (natDegree_hasseDeriv_le _ _))
 exact natDegree_mul_le.trans (by omega)
private theorem aq:∀ k:Fin 32,0<k.val->k.val≠1->k.val≠2->k.val≠4->k.val≠8->k.val≠16→
 ∃a:Fin 9,0<a.val/\a.val<k.val/\ ¬2∣k.val.choose a.val:=by decide +kernel
theorem jfL (q:F[X]) (k:ℕ) (hk:k<32)
 (a:k≠1) (b:k≠2) (d:k≠4) (e:k≠8) (g:k≠16):((klC q).leadingCoeff).coeff k=0:=by
 let j:=(klC q).natDegree
 change ((klC q).coeff j).coeff k=0
 by_cases h:k=0
 ·subst k
  unfold klC step here
  rw[←taylor_apply,coeff_sub,taylor_coeff,hasseDeriv_map,eval_map,eval₂_C_X,coeff_map,coeff_sub,
     hasseDeriv_coeff,Nat.zero_add,Nat.choose_self,Nat.cast_one,one_mul,coeff_C_zero,sub_self]
 obtain ⟨u,pos,small,odd⟩:=aq ⟨k,hk⟩ (Nat.pos_of_ne_zero h) a b d e g
 change u.val<k at small
 have nn:((k.choose u.val):F)≠0:=mt (CharP.cast_eq_zero_iff F 2 _).mp odd
 have z:=jfj q (j+k-u.val) u.val pos
 rw[coeff_eq_zero_of_natDegree_lt (p:=klC q) (show (klC q).natDegree<j+k-u.val by unfold j;omega),
    coeff_zero,Nat.sub_add_cancel (by omega)] at z
 rw[jfj _ _ _ (by omega)]
 apply (mul_eq_zero.mp (show (((j+k).choose k:F)*q.coeff (j+k))*(k.choose u.val:F)=0 from ?_)).resolve_right nn
 rw[mul_right_comm,←Nat.cast_mul,Nat.choose_mul small.le,Nat.cast_mul,mul_right_comm,←z,zero_mul]
theorem jfm (q:F[X]) (k:ℕ) (hk:q.natDegree<(klC q).natDegree+k):
 ((klC q).leadingCoeff).coeff k=0:=by
 by_cases h:k=0
 ·subst k;exact jfL q 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
 rw[←coeff_natDegree,jfj _ _ _ (by omega),coeff_eq_zero_of_natDegree_lt hk,mul_zero]
def jfc:List BF64:=[elt 0x48a4047e46666636,elt 0x40fa328e0d10357d,elt 0xac63674d30af6f77,elt 0x482481b30ee0b8be,elt 0x158cebefcd56f2e1,elt 0x820d3cfae28d6502,elt 0xf16f304adbd8eee6,elt 0x6d66064bc7a92dad]
theorem jgO:(mix (low6.take 8) jfc).take 8=[1,0,0,0,0,0,0,0]:=by decide +kernel
theorem jh2 (ι:BF64 →+* R) (xs:List BF64) (y:R) (nil:y^256=0):
 (leval ι xs y)^256=0:=by
 induction xs generalizing y with
 | nil=>simp[leval]
 | cons c cs ih=>
  rw[leval,show 256=2^8 by decide,add_pow_char_pow,show (2:ℕ)^8=256 by decide,mul_pow,nil,
    ih (y^2) (by rw[←pow_mul,mul_comm,pow_mul,nil,zero_pow (by decide)])]
  simp
theorem jh8 (ι:BF64 →+* R) (y:R) (nil:y^256=0):
 leval ι low6 (leval ι jfc y)=y:=by
 have step (s:List BF64):leval ι s (leval ι jfc y)=leval ι ((mix (s.take 8) jfc).take 8) y:=by
  rw[kUi ι s 8 _ (jh2 ι _ _ nil),←mix_val]
  exact kUi _ _ _ _ nil
 rw[step,jgO]
 simp [leval]
theorem jh4 (η:BF64 →+* F) (c u v l a b:F) (w:Ix->F)
 (dv:(Polynomial.X:F[X])^256∣∑i,C (w i)*shape (km7 c u v l (Polynomial.X^8) Polynomial.X) (linear η low6) a b i):
 (Polynomial.X:F[X])^256∣∑i,C (w i)*shape (km7 c u v l ((linear η jfc)^8) (linear η jfc)) Polynomial.X a b i:=by
 let I:=Ideal.span ({((Polynomial.X:F[X])^256)}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 let z:F →+* A:=q.comp C
 rw[← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with hs|ht
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=ht
 letI:CharP A 2:=charP_of_injective_ringHom z.injective 2
 let y:=q Polynomial.X
 let τ:=z.comp η
 let x:=leval τ jfc y
 have ny:y^256=0:=by
  unfold y
  rw[←map_pow];exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have nx:x^256=0:=by
  exact jh2 _ _ _ ny
 let ρ:=eval₂RingHom z x
 have lo:ρ (linear η low6)=q Polynomial.X:=by
  rw[show ρ (linear η low6)=(linear η low6).eval₂ z x from rfl,u0T]
  exact jh8 τ _ ny
 have xx:ρ Polynomial.X=q (linear η jfc):=by
  have ph:eval₂RingHom z y=q:=by ext <;> simp[z,y]
  conv => rhs;rw[←ph]
  simp only[ρ,coe_eval₂RingHom,eval₂_X,u0T];rfl
 have cc (a:F):ρ (C a)=q (C a):=by simp[ρ,z]
 obtain ⟨g,hg⟩:=dv
 have s:=congrArg ρ hg
 rw[map_mul,map_pow,show ρ Polynomial.X=x by simp[ρ],nx,zero_mul] at s
 simpa only [shape,km7,map_add,xx,map_sum,map_mul,map_sub,map_pow,lo,cc] using s
theorem jh0 (η:BF64 →+* F) (xs:List BF64) (n:ℕ) (hn:2<=n/\n<=7)
 (j t:Fin 4) (ht:t.val<=j.val): (linear η xs).coeff (2^n+j.val-t.val)=
  if t=j then η (YKN xs n) else 0:=by
 split
 ·subst t
  rw[Nat.add_sub_cancel,uek]
 by_contra ne
 obtain ⟨k,hk⟩:=usv η xs _ ne
 have low:2^2<=(2:ℕ)^n:=Nat.pow_le_pow_right (by decide) hn.1
 rcases le_or_gt k n with le|gt
 ·have:(2:ℕ)^k<=2^n:=Nat.pow_le_pow_right (by decide) le
  omega
 ·have:(2:ℕ)^(n+1)<=2^k:=Nat.pow_le_pow_right (by decide) gt
  rw[pow_succ] at this
  omega
theorem jh9 (η:BF64 →+* F) (c u v l a b:F) (w:Ix->F) (n:ℕ) (hn:2<=n/\n<=7)
 (j:Fin 4) (an:a≠0) (van:∀t:Fin 4,j.val<t.val->w (1,t)=0/\w (2,t)=0)
 (dv:(Polynomial.X:F[X])^256∣∑i,C (w i)*shape (km7 c u v l ((linear η jfc)^8) (linear η jfc)) Polynomial.X a b i):
 w (1,j)*(c*η (YKN (shift 3 jfc) n)+u*η (YKN jfc n)+
      v*η (YKN (shift 1 jfc) n)+l*η (YKN (shift 2 jfc) n))+
     w (2,j)*(c^2*η (YKN (shift 4 jfc) n)+u^2*η (YKN (shift 1 jfc) n)+
      v^2*η (YKN (shift 2 jfc) n)+l^2*η (YKN (shift 3 jfc) n))=0:=by
 let m:=2^n+j.val
 have z:=X_pow_dvd_iff.mp dv m (by unfold m;have lo:2^2<=(2:ℕ)^n:=Nat.pow_le_pow_right (by decide) hn.1;have hi:(2:ℕ)^n<=2^7:=Nat.pow_le_pow_right (by decide) hn.2;omega)
 have big (t:Fin 4):t.val<m:=by unfold m;have lo:2^2<=(2:ℕ)^n:=Nat.pow_le_pow_right (by decide) hn.1;have hi:(2:ℕ)^n<=2^7:=Nat.pow_le_pow_right (by decide) hn.2;omega
 let W (t:Fin 4):=(∑i:Fin 3,C (w (i,t))*shape (km7 c u v l ((linear η jfc)^8) (linear η jfc)) Polynomial.X a b (i,t))
 have one (t:Fin 4): (W t).coeff m=if t=j then
    a^2*(w (1,j)*(c*η (YKN (shift 3 jfc) n)+u*η (YKN jfc n)+
      v*η (YKN (shift 1 jfc) n)+l*η (YKN (shift 2 jfc) n))+
     w (2,j)*(c^2*η (YKN (shift 4 jfc) n)+u^2*η (YKN (shift 1 jfc) n)+
      v^2*η (YKN (shift 2 jfc) n)+l^2*η (YKN (shift 3 jfc) n))) else 0:=by
  have tt:m-t.val≠0:=by have:=big t;omega
  simp only[W,Fin.sum_univ_three,shape,Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 from rfl,
   Nat.sub_zero,show 2-1=1 by decide,show 2-2=0 by decide,pow_zero,pow_one,mul_one,one_mul,
   sub_pow_char,mul_pow,←map_pow C,
   coeff_add,coeff_C_mul,coeff_mul_X_pow',if_pos (big t).le,coeff_sub,coeff_C,if_neg tt]
  rcases le_or_gt t.val j.val with le|gt
  ·simp only [km7,add_pow_char,mul_pow,←map_pow C,←pow_mul,show 8*2=16 by decide,show 4*2=8 by decide,show 2*2=4 by decide]
   simp only [
    show (linear η jfc)^16=linear η (shift 4 jfc) from ujc η 4 jfc,
    show (linear η jfc)^2=linear η (shift 1 jfc) from ujc η 1 jfc,
    show (linear η jfc)^4=linear η (shift 2 jfc) from ujc η 2 jfc,
    show (linear η jfc)^8=linear η (shift 3 jfc) from ujc η 3 jfc,
    show 8*2=16 by decide,show 4*2=8 by decide,show 2*2=4 by decide,coeff_add,coeff_C_mul,m,jh0 η _ _ hn j t le]
   split <;> subst_vars <;> ring
  ·have nh:t≠j:=by omega
   simp only [if_neg nh,(van t gt).1,(van t gt).2,zero_mul,mul_zero,add_zero]
 rw[Fintype.sum_prod_type,Finset.sum_comm] at z
 change (∑t:Fin 4,W t).coeff m=0 at z
 rw[finsetSum_coeff] at z
 simp_rw[one] at z
 simp only[Finset.sum_ite_eq',Finset.mem_univ,if_true] at z
 exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ an)
def jfS:Fin 6->Fin 6->BF64:=![![elt 0x4b2b401e7086fa10,elt 0xbe4c4c5ceb4ab844,elt 0xa63363798312e0e6,elt 0x37ebe90a79fb0382,elt 0x6599df74538283e2,elt 0xc806d0a807753347],![elt 0x6f05ec4574d4953e,elt 0x498063d6b994e200,elt 0xbc96d3a8e0fc93b,elt 0x91823d6867be4253,elt 0x6db011737de13f74,elt 0x937da71a139bfd27],![elt 0x51e47c7bf67a2736,elt 0x904f69edf65961fe,elt 0x85c585e7418ed758,elt 0x494ff411dd9e5b58,elt 0x6667558a513f8393,elt 0x5fc137d7d9d8e65],![elt 0xad85cf4365b06112,elt 0xbbcaa5491525b70f,elt 0xef0ce355b8a433ff,elt 0x6501f640b915ce03,elt 0xb24e311af1636a49,elt 0xd7fc0e14400013d8],![elt 0x95528c0cbf09a791,elt 0xcea6056eb8202b77,elt 0x1741f294b07cbd6b,elt 0x802c9d823f1a7397,elt 0x23948504a0b34536,elt 0x58c76df2ead39d42],![elt 0xa0c9150814d29472,elt 0xcf7bb9e1562b8060,elt 0x8b870546d92ae5f3,elt 0xbe473fe574d66d06,elt 0x2c272624f34810b1,elt 0xbb88c3c3e99cf481]]
def jft (i:Fin 6):Fin 6->BF64:=
 ![YKN jfc (i.val+2),YKN (shift 1 jfc) (i.val+2),YKN (shift 2 jfc) (i.val+2),
  YKN (shift 3 jfc) (i.val+2),YKN (shift 4 jfc) (i.val+2),YKN (shift 5 jfc) (i.val+2)]
private theorem a9:∀i j:Fin 6,(∑k,jfS i k*jft k j)=(if j=i then 1 else 0):=by decide +kernel
private theorem av (η:BF64 →+* F) (v:Fin 6->F)
 (allRows:∀i:Fin 6,(∑j,v j*η (jft i j))=0) (i:Fin 6):
 v i=0:=by
 have total:(∑k,η (jfS i k)*(∑j,v j*η (jft k j)))=0:=by
  simp only[allRows,mul_zero,Finset.sum_const_zero]
 simp only[Finset.mul_sum] at total
 rw[Finset.sum_comm] at total
 simp_rw [mul_left_comm (η (jfS i _)),←map_mul,←Finset.mul_sum,←map_sum,a9] at total
 simpa using total
private theorem aw (η:BF64 →+* F) (c u v l x y:F) (ne:c≠0\/u≠0\/v≠0\/l≠0)
 (h:∀i:Fin 6,x*(c*η (YKN (shift 3 jfc) (i.val+2))+u*η (YKN jfc (i.val+2))+
      v*η (YKN (shift 1 jfc) (i.val+2))+l*η (YKN (shift 2 jfc) (i.val+2)))+
     y*(c^2*η (YKN (shift 4 jfc) (i.val+2))+u^2*η (YKN (shift 1 jfc) (i.val+2))+
      v^2*η (YKN (shift 2 jfc) (i.val+2))+l^2*η (YKN (shift 3 jfc) (i.val+2)))=0):
 x=0/\y=0:=by
 let V:Fin 6->F:=![x*u,x*v+y*u^2,x*l+y*v^2,x*c+y*l^2,y*c^2,0]
 have sol:=av η V (by
  intro i
  simp [Fin.sum_univ_succ,jft,V]
  linear_combination h i)
 have p:x*u=0:=sol 0
 have q:x*v+y*u^2=0:=sol 1
 have r:x*l+y*v^2=0:=sol 2
 have s:x*c+y*l^2=0:=sol 3
 have t:y*c^2=0:=sol 4
 by_cases cn:c=0
 ·subst c
  simp only [mul_zero,zero_add] at s
  by_cases ln:l=0
  ·subst l
   simp only [mul_zero,zero_add] at r
   by_cases vn:v=0
   ·subst v
    simp only [mul_zero,zero_add] at q
    have un:u≠0:=by simpa using ne
    exact ⟨(mul_eq_zero.mp p).resolve_right un,(mul_eq_zero.mp q).resolve_right (pow_ne_zero _ un)⟩
   have yz: y=0:=(mul_eq_zero.mp r).resolve_right (pow_ne_zero _ vn)
   rw[yz,zero_mul,add_zero] at q
   exact ⟨(mul_eq_zero.mp q).resolve_right vn,yz⟩
  have yz: y=0:=(mul_eq_zero.mp s).resolve_right (pow_ne_zero _ ln)
  rw[yz,zero_mul,add_zero] at r
  exact ⟨(mul_eq_zero.mp r).resolve_right ln,yz⟩
 have yz:y=0:=(mul_eq_zero.mp t).resolve_right (pow_ne_zero _ cn)
 rw[yz,zero_mul,add_zero] at s
 exact ⟨(mul_eq_zero.mp s).resolve_right cn,yz⟩
theorem kmn (η:BF64 →+* F) (c u v l:F) (ne:c≠0\/u≠0\/v≠0\/l≠0) (a b:F) (an:a≠0):
 Test 256 (shape (km7 c u v l (Polynomial.X^8) Polynomial.X) (linear η low6) a b):=by
 intro w dv
 have z:=jh4 η c u v l a b w dv
 have aux (j:Fin 4) (van:∀t:Fin 4,j.val<t.val->w (1,t)=0/\w (2,t)=0):w (1,j)=0/\w (2,j)=0:=
  aw η c u v l _ _ ne (fun i=>jh9 η c u v l a b w (i.val+2) (by omega) j an van z)
 have sol (j:Fin 4):w (1,j)=0/\w (2,j)=0:=by
  suffices ∀k:ℕ,∀j:Fin 4,4<=j.val+k->w (1,j)=0/\w (2,j)=0 from this 4 j (by omega)
  intro k
  induction k with
  | zero=>intro j hj;omega
  | succ k ih=>intro j hj;exact aux j (fun t ht=>ih t (by omega))
 rintro ⟨i,j⟩
 fin_cases i
 ·have cj:=X_pow_dvd_iff.mp z j.val (by omega)
  have van1 (t:Fin 4):w (1,t)=0:=(sol t).1
  have van2 (t:Fin 4):w (2,t)=0:=(sol t).2
  rw[Fintype.sum_prod_type,Fin.sum_univ_three] at cj
  simp only [van1,van2,map_zero,zero_mul,Finset.sum_const_zero,add_zero,shape,Fin.val_zero,
    Nat.sub_zero,pow_zero,mul_one,←map_pow C,finsetSum_coeff,coeff_C_mul,coeff_X_pow] at cj
  simp only [Fin.val_inj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at cj
  exact (mul_eq_zero.mp cj).resolve_right (pow_ne_zero _ an)
 ·exact (sol j).1
 ·exact (sol j).2
theorem kmg (q h:F[X]) (pos:0<(klC q).natDegree)
 (hi:q.natDegree<(klC q).natDegree+16):
 ∃c u v l:F,(c≠0\/u≠0\/v≠0\/l≠0)/\
  (C h+klC q).coeff (klC q).natDegree=km7 c u v l (Polynomial.X^8) Polynomial.X:=by
 let f:=(klC q).leadingCoeff
 have sum:f=km7 (f.coeff 8) (f.coeff 1) (f.coeff 2) (f.coeff 4) (Polynomial.X^8) Polynomial.X:=by
  ext k
  simp only [km7,coeff_add,coeff_C_mul,coeff_X,coeff_X_pow]
  by_cases a:k=1
  ·subst k;norm_num
  by_cases b:k=2
  ·subst k;norm_num
  by_cases d:k=4
  ·subst k;norm_num
  by_cases e:k=8
  ·subst k;norm_num
  rw[if_neg (Ne.symm a),if_neg b,if_neg d,if_neg e]
  simp only [mul_zero,add_zero]
  by_cases k0:k<16
  ·exact jfL q k (by omega) a b d e (by omega)
  exact jfm q k (by omega)
 refine ⟨f.coeff 8,f.coeff 1,f.coeff 2,f.coeff 4,?_,?_⟩
 ·by_contra! n
  rw[n.1,n.2.1,n.2.2.1,n.2.2.2] at sum
  simp only [km7,map_zero,zero_mul,add_zero] at sum
  have zz:klC q=0:=leadingCoeff_eq_zero.mp sum
  rw[zz,natDegree_zero] at pos
  omega
 rw[coeff_add,coeff_C,if_neg (by omega),zero_add,coeff_natDegree]
 exact sum
theorem jh5 (η:BF64 →+* F) (c u v l a b:F) (w:Ix->F)
 (dv:(Polynomial.X:F[X])^128∣∑i,C (w i)*shape (km7 c u v l (Polynomial.X^8) Polynomial.X) (linear η low5) a b i):
 (Polynomial.X:F[X])^128∣∑i,C (w i)*shape (km7 c u v l ((linear η jeY)^8) (linear η jeY)) Polynomial.X a b i:=by
 let I:=Ideal.span ({((Polynomial.X:F[X])^128)}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 let z:F →+* A:=q.comp C
 rw[← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with hs|ht
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=ht
 letI:CharP A 2:=charP_of_injective_ringHom z.injective 2
 let y:=q Polynomial.X
 let τ:=z.comp η
 let x:=leval τ jeY y
 have ny:y^128=0:=by
  unfold y
  rw[←map_pow];exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have nx:x^128=0:=by
  exact jgz _ _ _ ny
 let ρ:=eval₂RingHom z x
 have lo:ρ (linear η low5)=q Polynomial.X:=by
  rw[show ρ (linear η low5)=(linear η low5).eval₂ z x from rfl,u0T]
  exact (jgF τ _ ny).1
 have xx:ρ Polynomial.X=q (linear η jeY):=by
  have ph:eval₂RingHom z y=q:=by ext <;> simp[z,y]
  conv => rhs;rw[←ph]
  simp only[ρ,coe_eval₂RingHom,eval₂_X,u0T];rfl
 have cc (a:F):ρ (C a)=q (C a):=by simp[ρ,z]
 obtain ⟨g,hg⟩:=dv
 have s:=congrArg ρ hg
 rw[map_mul,map_pow,show ρ Polynomial.X=x by simp[ρ],nx,zero_mul] at s
 simpa only [shape,km7,map_add,xx,map_sum,map_mul,map_sub,map_pow,lo,cc] using s
theorem jh1 (η:BF64 →+* F) (xs:List BF64) (n:ℕ) (hn:2<=n/\n<=6)
 (j t:Fin 4) (ht:t.val<=j.val): (linear η xs).coeff (2^n+j.val-t.val)=
  if t=j then η (YKN xs n) else 0:=by
 split
 ·subst t
  rw[Nat.add_sub_cancel,uek]
 by_contra ne
 obtain ⟨k,hk⟩:=usv η xs _ ne
 have low:2^2<=(2:ℕ)^n:=Nat.pow_le_pow_right (by decide) hn.1
 rcases le_or_gt k n with le|gt
 ·have:(2:ℕ)^k<=2^n:=Nat.pow_le_pow_right (by decide) le
  omega
 ·have:(2:ℕ)^(n+1)<=2^k:=Nat.pow_le_pow_right (by decide) gt
  rw[pow_succ] at this
  omega
theorem jhA (η:BF64 →+* F) (c u v l a b:F) (w:Ix->F) (n:ℕ) (hn:2<=n/\n<=6)
 (j:Fin 4) (an:a≠0) (van:∀t:Fin 4,j.val<t.val->w (1,t)=0/\w (2,t)=0)
 (dv:(Polynomial.X:F[X])^128∣∑i,C (w i)*shape (km7 c u v l ((linear η jeY)^8) (linear η jeY)) Polynomial.X a b i):
 w (1,j)*(c*η (YKN (shift 3 jeY) n)+u*η (YKN jeY n)+
      v*η (YKN (shift 1 jeY) n)+l*η (YKN (shift 2 jeY) n))+
     w (2,j)*(c^2*η (YKN (shift 4 jeY) n)+u^2*η (YKN (shift 1 jeY) n)+
      v^2*η (YKN (shift 2 jeY) n)+l^2*η (YKN (shift 3 jeY) n))=0:=by
 let m:=2^n+j.val
 have z:=X_pow_dvd_iff.mp dv m (by unfold m;have lo:2^2<=(2:ℕ)^n:=Nat.pow_le_pow_right (by decide) hn.1;have hi:(2:ℕ)^n<=2^6:=Nat.pow_le_pow_right (by decide) hn.2;omega)
 have big (t:Fin 4):t.val<m:=by unfold m;have lo:2^2<=(2:ℕ)^n:=Nat.pow_le_pow_right (by decide) hn.1;have hi:(2:ℕ)^n<=2^6:=Nat.pow_le_pow_right (by decide) hn.2;omega
 let W (t:Fin 4):=(∑i:Fin 3,C (w (i,t))*shape (km7 c u v l ((linear η jeY)^8) (linear η jeY)) Polynomial.X a b (i,t))
 have one (t:Fin 4): (W t).coeff m=if t=j then
    a^2*(w (1,j)*(c*η (YKN (shift 3 jeY) n)+u*η (YKN jeY n)+
      v*η (YKN (shift 1 jeY) n)+l*η (YKN (shift 2 jeY) n))+
     w (2,j)*(c^2*η (YKN (shift 4 jeY) n)+u^2*η (YKN (shift 1 jeY) n)+
      v^2*η (YKN (shift 2 jeY) n)+l^2*η (YKN (shift 3 jeY) n))) else 0:=by
  have tt:m-t.val≠0:=by have:=big t;omega
  simp only[W,Fin.sum_univ_three,shape,Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 from rfl,
   Nat.sub_zero,show 2-1=1 by decide,show 2-2=0 by decide,pow_zero,pow_one,mul_one,one_mul,
   sub_pow_char,mul_pow,←map_pow C,
   coeff_add,coeff_C_mul,coeff_mul_X_pow',if_pos (big t).le,coeff_sub,coeff_C,if_neg tt]
  rcases le_or_gt t.val j.val with le|gt
  ·simp only [km7,add_pow_char,mul_pow,←map_pow C,←pow_mul,show 8*2=16 by decide,show 4*2=8 by decide,show 2*2=4 by decide]
   simp only [
    show (linear η jeY)^16=linear η (shift 4 jeY) from ujc η 4 jeY,
    show (linear η jeY)^2=linear η (shift 1 jeY) from ujc η 1 jeY,
    show (linear η jeY)^4=linear η (shift 2 jeY) from ujc η 2 jeY,
    show (linear η jeY)^8=linear η (shift 3 jeY) from ujc η 3 jeY,
    show 8*2=16 by decide,show 4*2=8 by decide,show 2*2=4 by decide,coeff_add,coeff_C_mul,m,jh1 η _ _ hn j t le]
   split <;> subst_vars <;> ring
  ·have nh:t≠j:=by omega
   simp only [if_neg nh,(van t gt).1,(van t gt).2,zero_mul,mul_zero,add_zero]
 rw[Fintype.sum_prod_type,Finset.sum_comm] at z
 change (∑t:Fin 4,W t).coeff m=0 at z
 rw[finsetSum_coeff] at z
 simp_rw[one] at z
 simp only[Finset.sum_ite_eq',Finset.mem_univ,if_true] at z
 exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ an)
def jg0:Fin 5->Fin 5->BF64:=![![elt 0xd410e506ee6b42f4,elt 0x4c912d945cbb4ae7,elt 0xbecfa3b62700e232,elt 0x54bdddd374573307,elt 0x1cfa89567f875f44],![elt 0xe66b46bdbe4ee744,elt 0x1cf17d6a53774b7e,elt 0x5041397a61f191fe,elt 0x501003d0dd61b8f5,elt 0xc1115d6389cfbcac],![elt 0x1a96a7b000e669e9,elt 0xf14724c53e3b23aa,elt 0x3535bd039ca58f72,elt 0x11e201c1829fee81,elt 0x36b3d070b28bc765],![elt 0xa6c24e91b9e37ee5,elt 0xc9763e3283158db6,elt 0x27db9dfa72d96157,elt 0x5cd42f6d7a036514,elt 0xda7f05db1f76352c],![elt 0x641eb5a1dc4f12d3,elt 0x3a34e8876982505f,elt 0xc96cef04790669ef,elt 0xac65cb4faf6c3d00,elt 0x974cb16257a28703]]
def jfK (i:Fin 5):Fin 5->BF64:=
 ![YKN jeY (i.val+2),YKN (shift 1 jeY) (i.val+2),YKN (shift 2 jeY) (i.val+2),
  YKN (shift 3 jeY) (i.val+2),YKN (shift 4 jeY) (i.val+2)]
private theorem ab:∀i j:Fin 5,(∑k,jg0 i k*jfK k j)=(if j=i then 1 else 0):=by decide +kernel
private theorem aA (η:BF64 →+* F) (v:Fin 5->F)
 (allRows:∀i:Fin 5,(∑j,v j*η (jfK i j))=0) (i:Fin 5):
 v i=0:=by
 have total:(∑k,η (jg0 i k)*(∑j,v j*η (jfK k j)))=0:=by
  simp only[allRows,mul_zero,Finset.sum_const_zero]
 simp only[Finset.mul_sum] at total
 rw[Finset.sum_comm] at total
 simp_rw [mul_left_comm (η (jg0 i _)),←map_mul,←Finset.mul_sum,←map_sum,ab] at total
 simpa using total
private theorem aB (η:BF64 →+* F) (c u v l x y:F) (ne:c≠0\/u≠0\/v≠0\/l≠0)
 (h:∀i:Fin 5,x*(c*η (YKN (shift 3 jeY) (i.val+2))+u*η (YKN jeY (i.val+2))+
      v*η (YKN (shift 1 jeY) (i.val+2))+l*η (YKN (shift 2 jeY) (i.val+2)))+
     y*(c^2*η (YKN (shift 4 jeY) (i.val+2))+u^2*η (YKN (shift 1 jeY) (i.val+2))+
      v^2*η (YKN (shift 2 jeY) (i.val+2))+l^2*η (YKN (shift 3 jeY) (i.val+2)))=0):
 x=0/\y=0:=by
 let V:Fin 5->F:=![x*u,x*v+y*u^2,x*l+y*v^2,x*c+y*l^2,y*c^2]
 have sol:=aA η V (by
  intro i
  simp [Fin.sum_univ_succ,jfK,V]
  linear_combination h i)
 have p:x*u=0:=sol 0
 have q:x*v+y*u^2=0:=sol 1
 have r:x*l+y*v^2=0:=sol 2
 have s:x*c+y*l^2=0:=sol 3
 have t:y*c^2=0:=sol 4
 by_cases cn:c=0
 ·subst c
  simp only [mul_zero,zero_add] at s
  by_cases ln:l=0
  ·subst l
   simp only [mul_zero,zero_add] at r
   by_cases vn:v=0
   ·subst v
    simp only [mul_zero,zero_add] at q
    have un:u≠0:=by simpa using ne
    exact ⟨(mul_eq_zero.mp p).resolve_right un,(mul_eq_zero.mp q).resolve_right (pow_ne_zero _ un)⟩
   have yz: y=0:=(mul_eq_zero.mp r).resolve_right (pow_ne_zero _ vn)
   rw[yz,zero_mul,add_zero] at q
   exact ⟨(mul_eq_zero.mp q).resolve_right vn,yz⟩
  have yz: y=0:=(mul_eq_zero.mp s).resolve_right (pow_ne_zero _ ln)
  rw[yz,zero_mul,add_zero] at r
  exact ⟨(mul_eq_zero.mp r).resolve_right ln,yz⟩
 have yz:y=0:=(mul_eq_zero.mp t).resolve_right (pow_ne_zero _ cn)
 rw[yz,zero_mul,add_zero] at s
 exact ⟨(mul_eq_zero.mp s).resolve_right cn,yz⟩
theorem kmo (η:BF64 →+* F) (c u v l:F) (ne:c≠0\/u≠0\/v≠0\/l≠0) (a b:F) (an:a≠0):
 Test 128 (shape (km7 c u v l (Polynomial.X^8) Polynomial.X) (linear η low5) a b):=by
 intro w dv
 have z:=jh5 η c u v l a b w dv
 have aux (j:Fin 4) (van:∀t:Fin 4,j.val<t.val->w (1,t)=0/\w (2,t)=0):w (1,j)=0/\w (2,j)=0:=
  aB η c u v l _ _ ne (fun i=>jhA η c u v l a b w (i.val+2) (by omega) j an van z)
 have sol (j:Fin 4):w (1,j)=0/\w (2,j)=0:=by
  suffices ∀k:ℕ,∀j:Fin 4,4<=j.val+k->w (1,j)=0/\w (2,j)=0 from this 4 j (by omega)
  intro k
  induction k with
  | zero=>intro j hj;omega
  | succ k ih=>intro j hj;exact aux j (fun t ht=>ih t (by omega))
 rintro ⟨i,j⟩
 fin_cases i
 ·have cj:=X_pow_dvd_iff.mp z j.val (by omega)
  have van1 (t:Fin 4):w (1,t)=0:=(sol t).1
  have van2 (t:Fin 4):w (2,t)=0:=(sol t).2
  rw[Fintype.sum_prod_type,Fin.sum_univ_three] at cj
  simp only [van1,van2,map_zero,zero_mul,Finset.sum_const_zero,add_zero,shape,Fin.val_zero,
    Nat.sub_zero,pow_zero,mul_one,←map_pow C,finsetSum_coeff,coeff_C_mul,coeff_X_pow] at cj
  simp only [Fin.val_inj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at cj
  exact (mul_eq_zero.mp cj).resolve_right (pow_ne_zero _ an)
 ·exact (sol j).1
 ·exact (sol j).2
private theorem aD:∀n:Fin 193,(n.val=64\/n.val=128\/n.val=192)->2∣n.val.choose 16:=by decide +kernel
private theorem aF:∀n:Fin 193,¬16∣n.val→
 (¬2∣n.val.choose 1)\/(¬2∣n.val.choose 2)\/(¬2∣n.val.choose 4)\/(¬2∣n.val.choose 8):=by decide +kernel
private theorem ak (q:F[X]) (top:q.natDegree=64\/q.natDegree=128\/q.natDegree=192)
 (hi:q.natDegree<(klC q).natDegree+32):((klC q).leadingCoeff).coeff 16=0:=by
 let j:=(klC q).natDegree
 change ((klC q).coeff j).coeff 16=0
 rw[jfj _ _ _ (by decide)]
 by_cases large:q.natDegree<j+16
 ·rw[coeff_eq_zero_of_natDegree_lt large,mul_zero]
 change q.natDegree<j+32 at hi
 by_cases eq:16∣j+16
 ·have h:=aD ⟨j+16,by omega⟩ (by dsimp;omega)
  rw[(CharP.cast_eq_zero_iff F 2 _).mpr h,zero_mul]
 have step (k:ℕ) (p:0<k) (b:k<16) (odd:¬2∣(j+16).choose k):q.coeff (j+16)=0:=by
  have z:=jfj q (j+16-k) k p
  rw[coeff_eq_zero_of_natDegree_lt (p:=klC q) (show (klC q).natDegree<j+16-k by unfold j;omega),
     coeff_zero,Nat.sub_add_cancel (by omega)] at z
  exact (mul_eq_zero.mp z.symm).resolve_left (mt (CharP.cast_eq_zero_iff F 2 _).mp odd)
 refine mul_eq_zero.mpr (Or.inr ?_)
 rcases aF ⟨j+16,by omega⟩ eq with h|h|h|h
 ·exact step 1 (by decide) (by decide) h
 ·exact step 2 (by decide) (by decide) h
 ·exact step 4 (by decide) (by decide) h
 exact step 8 (by decide) (by decide) h
theorem kmj (q h:F[X]) (pos:0<(klC q).natDegree)
 (top:q.natDegree=64\/q.natDegree=128\/q.natDegree=192)
 (hi:q.natDegree<(klC q).natDegree+32):
 ∃c u v l:F,(c≠0\/u≠0\/v≠0\/l≠0)/\
  (C h+klC q).coeff (klC q).natDegree=km7 c u v l (Polynomial.X^8) Polynomial.X:=by
 let f:=(klC q).leadingCoeff
 have sum:f=km7 (f.coeff 8) (f.coeff 1) (f.coeff 2) (f.coeff 4) (Polynomial.X^8) Polynomial.X:=by
  ext k
  simp only [km7,coeff_add,coeff_C_mul,coeff_X,coeff_X_pow]
  by_cases a:k=1
  ·subst k;norm_num
  by_cases b:k=2
  ·subst k;norm_num
  by_cases d:k=4
  ·subst k;norm_num
  by_cases e:k=8
  ·subst k;norm_num
  rw[if_neg (Ne.symm a),if_neg b,if_neg d,if_neg e]
  simp only [mul_zero,add_zero]
  by_cases s0:k=16
  ·subst k;exact ak q top hi
  by_cases k0:k<32
  ·exact jfL q k (by omega) a b d e (by omega)
  exact jfm q k (by omega)
 refine ⟨f.coeff 8,f.coeff 1,f.coeff 2,f.coeff 4,?_,?_⟩
 ·by_contra! n
  rw[n.1,n.2.1,n.2.2.1,n.2.2.2] at sum
  simp only [km7,map_zero,zero_mul,add_zero] at sum
  have zz:klC q=0:=leadingCoeff_eq_zero.mp sum
  rw[zz,natDegree_zero] at pos
  omega
 rw[coeff_add,coeff_C,if_neg (by omega),zero_add,coeff_natDegree]
 exact sum
theorem kmb (e p:F[X]) (en:e≠0) (lt:e.natDegree<p.natDegree):
 ∃q rem:F[X],e*q+rem=p/\rem.natDegree<=e.natDegree/\p.natDegree=e.natDegree+q.natDegree:=by
 have rd:(p%e).natDegree<=e.natDegree:=by
  by_cases h:e.natDegree=0
  ·have eu:IsUnit e:=Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw[degree_eq_natDegree en,h];rfl)
   rw[EuclideanDomain.mod_eq_zero.mpr eu.dvd,natDegree_zero];omega
  exact (natDegree_mod_lt p h).le
 have div:=EuclideanDomain.div_add_mod p e
 have nd:(e*(p/e)).natDegree=p.natDegree:=by
  rw[eq_sub_of_add_eq div]
  exact natDegree_sub_eq_left_of_natDegree_lt (by omega)
 have qn:p/e≠0:=by intro z;rw[z,mul_zero,natDegree_zero] at nd;omega
 rw[natDegree_mul en qn] at nd
 exact ⟨_,_,div,rd,nd.symm⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
