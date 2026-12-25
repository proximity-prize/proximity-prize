import ProximityPrize.SubmissionBinaryLower.JPaint65
set_option linter.all false

set_option Elab.async false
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
