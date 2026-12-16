import ProximityPrize.SubmissionBinaryLower.GroupOfFourthProjectiveGrid47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

theorem normalizeGraph48 (ct:ChartNative47 D) (tp:TInput47 D t)
    (b:Projective47 D U P S r t u ix loss)
    (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i)) :
    ∃V⊆U,U.card≤ V.card+4*t.natDegree ∧
      ∃ (A B:K→ K[X]) (g:K[X]), Graph47 D V A B r t u g ix loss ∧
      ∀i∈V,(EuclideanDomain.gcd (S i) (P i)).natDegree+(B i).natDegree≤ r.natDegree ∧
      (fitsProjective47 D (P i) (S i*t) t).card≤(fitsProjective47 D (A i) (B i*t) t).card := by
  obtain ⟨n⟩:=Projective47.normal47 ct tp
  obtain ⟨V,sub,sz,tm⟩:=n.trim U P S (fun i hi=>(b.base i hi).2.2.2.2.1) pair
  choose! A B d pa sb cop using fun i (hi:i∈V)=>factor47 (P i) (S i) (b.base i (sub hi)).1
  have dn (i:K) (hi:i∈V) : d i≠0 ∧ B i≠0 := by
    have h:= (b.base i (sub hi)).1
    rw [sb i hi] at h
    exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
  have dd (i:K) (hi:i∈V) : (d i).natDegree+(B i).natDegree=r.natDegree := by
    rw [←natDegree_mul (dn i hi).1 (dn i hi).2,←sb i hi,(b.base i (sub hi)).2.1]
  have dl (i:K) (hi:i∈V) : d i∣S i := ⟨_,sb i hi⟩
  have hn (i:K) (hi:i∈V) : liftH D (P i) (S i*t)=(d i)^4*liftH D (A i) (B i*t) := by
    rw [pa i hi,sb i hi,mul_assoc,hmul47]
  have cr (i:K) (hi:i∈V) : IsCoprime (d i) r :=
    (b.base i (sub hi)).2.2.2.2.2.of_isCoprime_of_dvd_left (dl i hi)
  refine ⟨V,sub,sz,A,B,n.G,⟨b.rn,b.tn,b.un,n.gn,b.ur,n.gt,b.rt,b.rc,b.clear,b.res,
    n.t_resultant,?_,cop,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨_,_,p,q,w,h⟩:=b.base i (sub hi)
    have div:B i∣S i:=⟨d i,(sb i hi).trans (mul_comm _ _)⟩
    exact ⟨(dn i hi).2,by have:=dd i hi;omega,p.of_isCoprime_of_dvd_left div,
      q.of_isCoprime_of_dvd_left div,w.of_isCoprime_of_dvd_left div,h.of_isCoprime_of_dvd_left div⟩
  · intro i hi
    by_cases z:A i=0
    · simp [z]
    have h:=b.deg i (sub hi)
    rw [pa i hi,natDegree_mul (dn i hi).1 z] at h
    have :=dd i hi
    omega
  · intro i hi
    obtain ⟨g,pn,_⟩:=b.graph i (sub hi)
    rw [pa i hi,sb i hi,mul_assoc,scale_lift47] at g
    rw [hn i hi] at pn
    exact ⟨(mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (dn i hi).1),right_ne_zero_of_mul pn⟩
  · intro i hi
    obtain ⟨_,_,M,e,mc⟩:=b.graph i (sub hi)
    exact take47 (dn i hi).1 (cr i hi)
      ((cr i hi).pow_right.of_isCoprime_of_dvd_right b.ur) ((hn i hi).symm.trans e) mc
  · intro i hi
    have cp: IsCoprime (d i) t := (b.base i (sub hi)).2.2.2.2.1.of_isCoprime_of_dvd_left (dl i hi)
    exact take47 (dn i hi).1 cp (cp.of_isCoprime_of_dvd_right n.gt)
      ((hn i hi).symm.trans (n.hform (P i) (S i))) (tm i hi).symm
  · intro i hi
    have h:=(b.base i (sub hi)).2.2.1.of_isCoprime_of_dvd_left (dl i hi)
    apply (b.many i (sub hi)).trans
    apply Nat.add_le_add_right
    apply Finset.card_le_card
    intro k hk
    obtain ⟨mem,w,e⟩:=Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
    rw [pa i hi,sb i hi,mul_assoc,eval_mul,eval_mul] at e
    apply mul_left_cancel₀ (grid_unit47 h k)
    rw [e]
    ring
  · intro i hi j hj ne
    obtain ⟨nz,v⟩:=b.pair i (sub hi) j (sub hj) ne
    have eq:P i*S j+P j*S i=d i*d j*(A i*B j+A j*B i):=by
      rw [pa i hi,sb i hi,pa j hj,sb j hj]
      ring
    rw [eq] at nz v
    exact ⟨right_ne_zero_of_mul nz,((cr i hi).mul_left (cr j hj)).symm.dvd_of_dvd_mul_left v⟩

  · intro i hi
    constructor
    · have h:EuclideanDomain.gcd (S i) (P i)∣d i:=by
        obtain ⟨l,r,E⟩:=cop i hi
        have h1:=EuclideanDomain.gcd_dvd_left (S i) (P i)
        have h2:=EuclideanDomain.gcd_dvd_right (S i) (P i)
        have r0:=dvd_add (dvd_mul_of_dvd_right h2 l) (dvd_mul_of_dvd_right h1 r)
        convert r0 using 1
        rw [pa i hi,sb i hi]
        linear_combination -(d i)*E
      exact (Nat.add_le_add_right (natDegree_le_of_dvd h (dn i hi).1) _).trans (dd i hi).le
    · have h:=(b.base i (sub hi)).2.2.1.of_isCoprime_of_dvd_left (dl i hi)
      apply Finset.card_le_card
      intro k hk
      obtain ⟨mem,w,e⟩:=Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
      rw [pa i hi,sb i hi,mul_assoc,eval_mul,eval_mul] at e
      apply mul_left_cancel₀ (grid_unit47 h k)
      rw [e]
      ring

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
