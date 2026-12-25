import ProximityPrize.SubmissionBinaryLower.JMass52
set_option linter.all false

set_option Elab.async false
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
