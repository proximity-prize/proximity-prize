import ProximityPrize.SubmissionBinaryLower.BetaStep60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
namespace Jet60
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
variable {x:F} {f g h:FractionRing F[X]} {i j k:ℤ}
variable {A T V W J R U:FractionRing F[X]} {z t b:ℤ}
set_option linter.unusedSectionVars false
structure Tape (A T:Q) where
 R:Q
 U:Q
 j:ℕ
 cap:j≤4
 a:j=0→∂ A≠0
 az:1≤ j→∂ A=0
 s:j=1→∂ T≠0
 sz:2≤ j→∂ T=0
 rr:2≤ j→R^2=T*A
 r:j=2→∂ R≠0
 rz:3≤ j→∂ R=0
 uu:3≤ j→U^2=T*R
 u:j=3→∂ U≠0
 uz:4≤ j→∂ U=0
theorem tower (A T:Q):Nonempty (Tape A T):=by
 by_cases a:∂ A=0
 ·by_cases s:∂ T=0
  ·obtain ⟨R,rs⟩:=(rational_derivative_eq_zero_iff_square (T*A)).mp (by
    rw[rationalDerivative_mul,s,a,zero_mul,mul_zero,add_zero])
   by_cases r:∂ R=0
   ·obtain ⟨U,us⟩:=(rational_derivative_eq_zero_iff_square (T*R)).mp (by
     rw[rationalDerivative_mul,s,r,zero_mul,mul_zero,add_zero])
    by_cases u:∂ U=0
    ·exact ⟨⟨R,U,4,by decide,by simp,fun _=>a,by simp,fun _=>s,fun _=>rs.symm,by simp,
      fun _=>r,fun _=>us.symm,by simp,fun _=>u⟩⟩
    ·exact ⟨⟨R,U,3,by decide,by simp,fun _=>a,by simp,fun _=>s,fun _=>rs.symm,by simp,
      fun _=>r,fun _=>us.symm,fun _=>u,by simp⟩⟩
   ·exact ⟨⟨R,0,2,by decide,by simp,fun _=>a,by simp,fun _=>s,fun _=>rs.symm,
     fun _=>r,by simp,by simp,by simp,by simp⟩⟩
  ·exact ⟨⟨0,0,1,by decide,by simp,fun _=>a,fun _=>s,by simp,by simp,by simp,
    by simp,by simp,by simp,by simp⟩⟩
 exact ⟨⟨0,0,0,by decide,fun _=>a,by simp,by simp,by simp,by simp,by simp,by simp,by simp,
   by simp,by simp⟩⟩
noncomputable def Tape.fee (D:Tape A T) (x:F):ℤ:=
 if D.j=0 then ord x (∂ A/A) else if D.j=1 then ord x (∂ T/T) else
 if D.j=2 then ord x (∂ D.R/D.R) else if D.j=3 then ord x (∂ D.U/D.U) else 0
theorem Tape.f0 (D:Tape A T) (h:D.j=0):D.fee x=ord x (∂ A/A):=by simp[fee,h]
theorem Tape.f1 (D:Tape A T) (h:D.j=1):D.fee x=ord x (∂ T/T):=by simp[fee,h]
theorem Tape.f2 (D:Tape A T) (h:D.j=2):D.fee x=ord x (∂ D.R/D.R):=by simp[fee,h]
theorem Tape.f3 (D:Tape A T) (h:D.j=3):D.fee x=ord x (∂ D.U/D.U):=by simp[fee,h]
theorem Tape.f4 (D:Tape A T) (h:D.j=4):D.fee x=0:=by simp[fee,h]
structure Floor60 (j:ℕ) (z t φ:ℤ):Prop where
 cap:j≤4
 a:j=0→ -(z%2)≤φ
 az:1≤ j→z%2=0
 s:j=1→ -(t%2)≤φ
 sz:2≤ j→t%2=0
 r:j=2→ -(((z+t)/2)%2)≤φ
 rz:3≤ j→((z+t)/2)%2=0
 u:j=3→ -((((z+t)/2+t)/2)%2)≤φ
 uz:4≤ j→(((z+t)/2+t)/2)%2=0
 end0:j=4→φ=0
theorem Tape.fl (D:Tape A T) (h:At x A z) (p:At x T t):
 Floor60 D.j z t (D.fee x):=by
 have hR (m:2≤D.j):At x D.R ((z+t)/2):=by
  have f:At x (D.R^2) (t+z):=by rw[D.rr m];exact p.prod h
  obtain ⟨c,n⟩:=f.root 2 (by decide)
  exact ⟨n,by omega⟩
 have hU (m:3≤D.j):At x D.U (((z+t)/2+t)/2):=by
  have f:At x (D.U^2) (t+(z+t)/2):=by rw[D.uu m];exact p.prod (hR (by omega))
  obtain ⟨c,n⟩:=f.root 2 (by decide)
  exact ⟨n,by omega⟩
 refine ⟨D.cap,?_,?_,?_,?_,?_,?_,?_,?_,D.f4⟩
 ·intro c;rw[D.f0 c,←h.2];exact terminal_log_lower _ h.1 (D.a c)
 ·intro c;exact h.even (Or.inl (D.az c))
 ·intro c;rw[D.f1 c,←p.2];exact terminal_log_lower _ p.1 (D.s c)
 ·intro c;exact p.even (Or.inl (D.sz c))
 ·intro c
  have d:=hR c.ge
  rw[D.f2 c,←d.2]
  exact terminal_log_lower _ d.1 (D.r c)
 ·intro c;exact (hR (by omega)).even (Or.inl (D.rz c))
 ·intro c
  have d:=hU c.ge
  rw[D.f3 c,←d.2]
  exact terminal_log_lower _ d.1 (D.u c)
 ·intro c;exact (hU (by omega)).even (Or.inl (D.uz c))
theorem Floor60.shift {j:ℕ} {φ n:ℤ}
 (h:Floor60 j (z-24*n) (t-16*n) φ):Floor60 j z t φ:=by
 have a:(z-24*n)%2=z%2:=by omega
 have e:(t-16*n)%2=t%2:=by omega
 have r:((z-24*n+(t-16*n))/2)%2=((z+t)/2)%2:=by omega
 have u:(((z-24*n+(t-16*n))/2+(t-16*n))/2)%2=(((z+t)/2+t)/2)%2:=by omega
 obtain ⟨c,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩:=h
 rw[a] at x1 x2
 rw[e] at x3 x4
 rw[r] at x5 x6
 rw[u] at x7 x8
 exact ⟨c,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩
theorem Floor60.miss {j:ℕ} {φ:ℤ} (h:Floor60 j 0 0 φ):0≤φ:=by
 rcases h with ⟨c,v,_,w,_,p,_,q,_,k⟩
 norm_num at v w p q
 omega
theorem fee_sum64 (f:G) (df:∂ f≠0) (baseq:Finset L)
 (support:∀ x∉baseq,0≤ord x (∂ f/f)):(∑ x∈baseq,ord x (∂ f/f))≤0:=by
 have nf:f≠0:=by intro z;rw[z] at df;exact df (by simpa using rationalDerivative_square (0:G))
 let g:=∂ f/f
 let V:=baseq ∪ ((ratModel g).num.roots.toFinset ∪ (ratModel g).denom.roots.toFinset)
 have h:(∑ x∈V,ord x g)≤ -1:=by
  rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)]
  exact terminal_log_degree nf df
 exact (Finset.sum_le_sum_of_subset_of_nonneg (s:=baseq) (t:=V) Finset.subset_union_left
  (fun x _=>support x)).trans (h.trans (by decide))
theorem Tape.sum {A T:G} (D:Tape A T) (baseq:Finset L)
 (support:∀ x∉baseq,0≤D.fee x):(∑ x∈baseq,D.fee x)≤0:=by
 have u:=D.cap
 interval_cases h:D.j
 ·simp only[D.f0 h] at support ⊢;exact fee_sum64 _ (D.a h) _ support
 ·simp only[D.f1 h] at support ⊢;exact fee_sum64 _ (D.s h) _ support
 ·simp only[D.f2 h] at support ⊢;exact fee_sum64 _ (D.r h) _ support
 ·simp only[D.f3 h] at support ⊢;exact fee_sum64 _ (D.u h) _ support
 ·simp[D.f4 h]
