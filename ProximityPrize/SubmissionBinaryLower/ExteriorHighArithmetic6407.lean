import ProximityPrize.SubmissionBinaryLower.SphericalBound6407
import ProximityPrize.SubmissionBinaryLower.ScalarConcentration6407
set_option Elab.async false

-- merged module ExteriorIncidence6407
section Merged_ExteriorIncidence6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorIncidence

open B6407SphericalTensor
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

section Incidence
variable {I J U : Type*} [Fintype I] [Fintype J] [Fintype U] [DecidableEq I] [DecidableEq J]

noncomputable def indicator {V : Type*} [DecidableEq V] (s : Finset V) (x : V) : ℝ := if x∈s then 1 else 0

theorem indicator_sum {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V) :
    (∑ x,indicator s x)=(s.card:ℝ) := by
  simp [indicator,Finset.sum_ite_mem]

theorem indicator_product {V : Type*} [DecidableEq V] (s t : Finset V) (x : V) :
    indicator s x*indicator t x=indicator (s∩t) x := by
  by_cases hs : x∈s <;> by_cases ht : x∈t <;> simp [indicator,hs,ht]

private theorem centered_dot {V : Type*} [Fintype V] [DecidableEq V] (s t : Finset V) (a : ℕ)
    (hs : s.card=a) (ht : t.card=a) (dp : (0:ℝ)<Fintype.card V) :
    (∑ x : V,(indicator s x-(a:ℝ)/Fintype.card V)*
      (indicator t x-(a:ℝ)/Fintype.card V))=
      ((s∩t).card:ℝ)-(a:ℝ)^2/Fintype.card V := by
  let m := (a:ℝ)/Fintype.card V
  have frame (x : V) : (indicator s x-m)*(indicator t x-m)=
      indicator (s∩t) x - m*indicator s x - m*indicator t x + m*m := by
    rw [←indicator_product]
    ring
  change (∑ x,(indicator s x-m)*(indicator t x-m))=_
  simp_rw [frame,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp only [indicator_sum,hs,ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  dsimp only [m]
  field_simp
  <;> ring

noncomputable def mean (N n A r : ℕ) : ℝ := (A:ℝ)^2/N+(r:ℝ)^2/n

noncomputable def variance (N n A r : ℕ) : ℝ := (A:ℝ)+r-mean N n A r

theorem count_of_subsets (s : U→Finset I) (t : U→Finset J)
    (N n A r w : ℕ) (hI : Fintype.card I=N) (hJ : Fintype.card J=n)
    (np : 0<n) (large : 2097152≤N+n) (small : N+n≤2364278) (Np : 0<N)
    (cs : ∀ x,(s x).card=A) (ct : ∀ x,(t x).card=r)
    (overlap : ∀ x y,x≠y → (s x∩s y).card+(t x∩t y).card≤w)
    (vp : 0<variance N n A r)
    (math : (w:ℝ)≤mean N n A r ∨
      ((N+n:ℕ):ℝ)*((w:ℝ)-mean N n A r)^2≤(33/20:ℝ)^2*(variance N n A r)^2) :
    Fintype.card U≤19248242894222223 := by
  let nu := variance N n A r
  let denom := Real.sqrt nu
  have ds : denom^2=nu := Real.sq_sqrt vp.le
  let v (x : U) (j : I⊕J) : ℝ :=
    (j.elim (fun i => indicator (s x) i-(A:ℝ)/N)
      (fun i => indicator (t x) i-(r:ℝ)/n))/denom
  have cdot (x y : U) :
      dot (v x) (v y)=(((s x∩s y).card:ℝ)+(t x∩t y).card-mean N n A r)/nu := by
    unfold dot
    rw [Fintype.sum_sum_type]
    simp only [v,Sum.elim_inl,Sum.elim_inr,div_mul_div_comm]
    simp_rw [←Finset.sum_div]
    have ci := centered_dot (s x) (s y) A (cs x) (cs y)
      (by rw [hI]; exact_mod_cast Np)
    have cj := centered_dot (t x) (t y) r (ct x) (ct y)
      (by rw [hJ]; exact_mod_cast np)
    rw [hI] at ci
    rw [hJ] at cj
    rw [ci,cj,←add_div,←pow_two,ds]
    unfold mean
    congr 1
    ring
  have unit (x : U) : dot (v x) (v x)=1 := by
    rw [cdot,Finset.inter_self,Finset.inter_self,cs x,ct x]
    change nu/nu=1
    exact div_self (ne_of_gt vp)
  have dim : Fintype.card (I⊕J)=N+n := by rw [Fintype.card_sum,hI,hJ]
  apply finiteSphere_bound v unit (by rw [dim]; exact large) (by rw [dim]; exact small)
  intro x y xy
  rw [dim,cdot]
  let d := ((N+n:ℕ):ℝ)
  have q0 : 0≤Real.sqrt d := Real.sqrt_nonneg _
  have d0 : 0≤d := Nat.cast_nonneg _
  have h := overlap x y xy
  have h' : ((s x∩s y).card:ℝ)+(t x∩t y).card≤w := by exact_mod_cast h
  apply (mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right vp).2
    (sub_le_sub_right h' _)) q0).trans
  rw [←mul_div_assoc]
  apply (div_le_iff₀ vp).mpr
  rcases math with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos q0 (sub_nonpos.mpr h)).trans
      (by positivity)
  · have sq : (Real.sqrt d*((w:ℝ)-mean N n A r))^2≤((33/20:ℝ)*nu)^2 := by
      rw [mul_pow,Real.sq_sqrt d0,mul_pow]
      exact h
    change Real.sqrt d*((w:ℝ)-mean N n A r)≤(33/20:ℝ)*nu
    by_contra! gt
    have pos : 0<(33/20:ℝ)*nu := by positivity
    have prod := mul_pos (sub_pos.mpr gt) (show 0<Real.sqrt d*((w:ℝ)-mean N n A r)+(33/20:ℝ)*nu by linarith)
    nlinarith

end Incidence

section Native

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6407HardScalarResidual (fits)
open B6407HybridP64 (A)
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {J : Type*} [Fintype J]

noncomputable def exteriorFits (x : J↪K) (v : J→K) (P : K[X]) : Finset J :=
  Finset.univ.filter fun i => P.eval (x i)=v i

noncomputable def exteriorFitsOver {L : Type*} [Field L] (ι : K→+*L)
    (x : J↪L) (v : J→L) (P : K[X]) : Finset J :=
  Finset.univ.filter fun i => (P.map ι).eval (x i)=v i

@[simp] theorem exteriorFitsOver_id (x : J↪K) (v : J→K) (P : K[X]) :
    exteriorFitsOver (RingHom.id K) x v P=exteriorFits x v P := by
  simp [exteriorFitsOver,exteriorFits]

private theorem combined_overlap_over {L : Type*} [Field L] (ι : K→+*L)
    (x : J↪L) (u : I→K) (v : J→L)
    (apart : ∀ i j,ι (BinaryIRSProfile.domain i)≠x j)
    (P Q : K[X]) (p : P.natDegree≤wY) (q : Q.natDegree≤wY) (ne : P≠Q) :
    (fits u P∩fits u Q).card+(exteriorFitsOver ι x v P∩exteriorFitsOver ι x v Q).card≤wY := by
  let domain := BinaryIRSProfile.domain.trans ⟨ι,ι.injective⟩
  let s := (fits u P∩fits u Q).map domain
  let t := (exteriorFitsOver ι x v P∩exteriorFitsOver ι x v Q).map x
  have disj : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro z zs zt
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp zs
    obtain ⟨j,_,e⟩ := Finset.mem_map.mp zt
    exact apart i j e.symm
  have nz : (P-Q).map ι≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (sub_ne_zero.mpr ne)
  have d : ((P-Q).map ι).natDegree≤wY := natDegree_map_le.trans
    ((natDegree_sub_le _ _).trans (max_le p q))
  have sub : s.disjUnion t disj⊆((P-Q).map ι).roots.toFinset := by
    intro z hz
    rcases Finset.mem_disjUnion.mp hz with good|good
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp good
      obtain ⟨hp,hq⟩ := Finset.mem_inter.mp hi
      exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (by
        change ((P-Q).map ι).eval (ι (BinaryIRSProfile.domain i))=0
        rw [eval_map_apply]
        simp [eval_sub,(Finset.mem_filter.mp hp).2,(Finset.mem_filter.mp hq).2]))
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp good
      obtain ⟨hp,hq⟩ := Finset.mem_inter.mp hj
      exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (by
        simp [Polynomial.map_sub,eval_sub,(Finset.mem_filter.mp hp).2,(Finset.mem_filter.mp hq).2]))
  have le := (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans d))
  simpa only [Finset.card_disjUnion,s,t,Finset.card_map] using le

/-- Native high-exterior-fit scalar bound from a single interval's overlap
inequality. The common exterior ordinates are fixed for every witness. -/
theorem high_fit_list_over {L : Type*} [Field L] (ι : K→+*L)
    (x : J↪L) (u : I→K) (v : J→L)
    (apart : ∀ i j,ι (BinaryIRSProfile.domain i)≠x j)
    (n r : ℕ) (nJ : Fintype.card J=n) (np : 0<n) (nmax : n≤267126)
    (vp : 0<variance 2097152 n 1482349 r)
    (math : (1048575:ℝ)≤mean 2097152 n 1482349 r ∨
      ((2097152+n:ℕ):ℝ)*(1048575-mean 2097152 n 1482349 r)^2 ≤
        (33/20:ℝ)^2*(variance 2097152 n 1482349 r)^2)
    (S : Finset (K[X])) (pd : ∀ P∈S,P.natDegree≤wY)
    (pa : ∀ P∈S,A≤(fits u P).card)
    (pe : ∀ P∈S,r≤(exteriorFitsOver ι x v P).card) :
    S.card≤19248242894222223 := by
  have hs (P : S) := Finset.exists_subset_card_eq (pa P.val P.property)
  have ht (P : S) := Finset.exists_subset_card_eq (pe P.val P.property)
  choose s ss hsCard using hs
  choose t tt htCard using ht
  have hN : Fintype.card I=2097152 := BinaryLargeGap.index_card
  have overlap (P Q : S) (diff : P≠Q) :
      (s P∩s Q).card+(t P∩t Q).card≤1048575 := by
    have hn : P.val≠Q.val := fun h => diff (Subtype.ext h)
    have full := combined_overlap_over ι x u v apart P.val Q.val (pd _ P.property) (pd _ Q.property) hn
    exact (Nat.add_le_add (Finset.card_le_card (Finset.inter_subset_inter (ss P) (ss Q)))
      (Finset.card_le_card (Finset.inter_subset_inter (tt P) (tt Q)))).trans full
  have out := count_of_subsets s t 2097152 n 1482349 r 1048575 hN nJ np (by omega)
    (by omega) (by decide) hsCard htCard overlap vp math
  simpa only [Fintype.card_coe] using out


end Native

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorIncidence

end Merged_ExteriorIncidence6407

-- merged module ExteriorHighArithmetic6407
section Merged_ExteriorHighArithmetic6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorIncidence

set_option autoImplicit false
set_option maxHeartbeats 1500000

def HighArithmetic (n r : ℕ) : Prop :=
  0<n ∧ n≤267126 ∧ 0<variance 2097152 n 1482349 r ∧
    ((1048575:ℝ)≤mean 2097152 n 1482349 r ∨
      ((2097152+n:ℕ):ℝ)*(1048575-mean 2097152 n 1482349 r)^2 ≤
        (33/20:ℝ)^2*(variance 2097152 n 1482349 r)^2)

/-- The shared high-fit cutoff intervals and original exterior-node counts. -/
def highCells : List (ℕ×ℕ×ℕ×ℕ) :=
  [(219365,225335,181106,7492),
   (225336,231305,190062,7684),
   (231306,234290,199017,7872),
   (234291,237275,203495,7965),
   (237276,240260,207972,8057),
   (240261,243245,212450,8148),
   (243246,246231,216927,8238),
   (246232,249216,221406,8328),
   (249217,250709,225884,8417),
   (250710,252201,228123,8461),
   (252202,253694,230361,8505),
   (253695,255186,232601,8548),
   (255187,256679,234839,8592),
   (256680,258171,237078,8635),
   (258172,259664,239316,8678),
   (259665,261156,241556,8721),
   (261157,262649,243794,8764),
   (262650,264141,246033,8807),
   (264142,264888,248271,8849),
   (264889,265634,249392,8871),
   (265635,267126,250511,8892)]

private theorem high0 : HighArithmetic 181106 7492 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high1 : HighArithmetic 190062 7684 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high2 : HighArithmetic 199017 7872 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high3 : HighArithmetic 203495 7965 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high4 : HighArithmetic 207972 8057 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high5 : HighArithmetic 212450 8148 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high6 : HighArithmetic 216927 8238 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high7 : HighArithmetic 221406 8328 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high8 : HighArithmetic 225884 8417 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high9 : HighArithmetic 228123 8461 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high10 : HighArithmetic 230361 8505 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high11 : HighArithmetic 232601 8548 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high12 : HighArithmetic 234839 8592 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high13 : HighArithmetic 237078 8635 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high14 : HighArithmetic 239316 8678 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high15 : HighArithmetic 241556 8721 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high16 : HighArithmetic 243794 8764 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high17 : HighArithmetic 246033 8807 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high18 : HighArithmetic 248271 8849 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high19 : HighArithmetic 249392 8871 := by
  norm_num [HighArithmetic,variance,mean]

private theorem high20 : HighArithmetic 250511 8892 := by
  norm_num [HighArithmetic,variance,mean]

theorem high_arithmetic_of_cell {l h n r : ℕ} (row : (l,h,n,r)∈highCells) :
    HighArithmetic n r := by
  simp only [highCells,List.mem_cons,List.not_mem_nil,or_false] at row
  rcases row with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high0
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high1
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high2
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high3
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high4
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high5
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high6
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high7
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high8
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high9
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high10
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high11
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high12
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high13
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high14
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high15
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high16
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high17
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high18
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high19
  · have eq := congrArg (fun x : ℕ×ℕ×ℕ×ℕ => x.2.2) e
    have ⟨hn,hr⟩ := Prod.mk.inj eq
    rw [hn,hr]
    exact high20
/-- The numerical high-fit cutoff on each of the 21 closed intervals.
The selected number of exterior nodes is at most the geometric lower bound. -/
theorem high_arithmetic_cover (t : ℕ) (lo : 219365≤t) (hi : t≤267126) :
    ∃ l h n r : ℕ, (l,h,n,r)∈highCells ∧ l≤t ∧ t≤h ∧
      n≤t-(267126-t)/2-14379 ∧ HighArithmetic n r := by
  have cov :
      (219365≤t ∧ t≤225335) ∨
      (225336≤t ∧ t≤231305) ∨
      (231306≤t ∧ t≤234290) ∨
      (234291≤t ∧ t≤237275) ∨
      (237276≤t ∧ t≤240260) ∨
      (240261≤t ∧ t≤243245) ∨
      (243246≤t ∧ t≤246231) ∨
      (246232≤t ∧ t≤249216) ∨
      (249217≤t ∧ t≤250709) ∨
      (250710≤t ∧ t≤252201) ∨
      (252202≤t ∧ t≤253694) ∨
      (253695≤t ∧ t≤255186) ∨
      (255187≤t ∧ t≤256679) ∨
      (256680≤t ∧ t≤258171) ∨
      (258172≤t ∧ t≤259664) ∨
      (259665≤t ∧ t≤261156) ∨
      (261157≤t ∧ t≤262649) ∨
      (262650≤t ∧ t≤264141) ∨
      (264142≤t ∧ t≤264888) ∨
      (264889≤t ∧ t≤265634) ∨
      (265635≤t ∧ t≤267126) := by omega
  rcases cov with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20
  · exact ⟨219365,225335,181106,7492,by decide,h0.1,h0.2,by omega,high0⟩
  · exact ⟨225336,231305,190062,7684,by decide,h1.1,h1.2,by omega,high1⟩
  · exact ⟨231306,234290,199017,7872,by decide,h2.1,h2.2,by omega,high2⟩
  · exact ⟨234291,237275,203495,7965,by decide,h3.1,h3.2,by omega,high3⟩
  · exact ⟨237276,240260,207972,8057,by decide,h4.1,h4.2,by omega,high4⟩
  · exact ⟨240261,243245,212450,8148,by decide,h5.1,h5.2,by omega,high5⟩
  · exact ⟨243246,246231,216927,8238,by decide,h6.1,h6.2,by omega,high6⟩
  · exact ⟨246232,249216,221406,8328,by decide,h7.1,h7.2,by omega,high7⟩
  · exact ⟨249217,250709,225884,8417,by decide,h8.1,h8.2,by omega,high8⟩
  · exact ⟨250710,252201,228123,8461,by decide,h9.1,h9.2,by omega,high9⟩
  · exact ⟨252202,253694,230361,8505,by decide,h10.1,h10.2,by omega,high10⟩
  · exact ⟨253695,255186,232601,8548,by decide,h11.1,h11.2,by omega,high11⟩
  · exact ⟨255187,256679,234839,8592,by decide,h12.1,h12.2,by omega,high12⟩
  · exact ⟨256680,258171,237078,8635,by decide,h13.1,h13.2,by omega,high13⟩
  · exact ⟨258172,259664,239316,8678,by decide,h14.1,h14.2,by omega,high14⟩
  · exact ⟨259665,261156,241556,8721,by decide,h15.1,h15.2,by omega,high15⟩
  · exact ⟨261157,262649,243794,8764,by decide,h16.1,h16.2,by omega,high16⟩
  · exact ⟨262650,264141,246033,8807,by decide,h17.1,h17.2,by omega,high17⟩
  · exact ⟨264142,264888,248271,8849,by decide,h18.1,h18.2,by omega,high18⟩
  · exact ⟨264889,265634,249392,8871,by decide,h19.1,h19.2,by omega,high19⟩
  · exact ⟨265635,267126,250511,8892,by decide,h20.1,h20.2,by omega,high20⟩

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6407HardScalarResidual (fits)
open B6407HybridP64 (A)
open scoped Classical

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index


/-- High-fit half of a shared interval receipt, presented as a filtered native
list for use in the final scalar split. -/
theorem high_filter_of_cell_over {J L : Type*} [Fintype J] [Field L] (ι : K→+*L)
    (x : J↪L) (u : I→K) (v : J→L)
    (apart : ∀ i j,ι (BinaryIRSProfile.domain i)≠x j)
    {l h n r : ℕ} (row : (l,h,n,r)∈highCells) (nJ : Fintype.card J=n)
    (S : Finset (K[X])) (pd : ∀ P∈S,P.natDegree≤wY)
    (pa : ∀ P∈S,A≤(fits u P).card) :
    (S.filter fun P => r≤(exteriorFitsOver ι x v P).card).card≤19248242894222223 := by
  obtain ⟨np,nmax,vp,math⟩ := high_arithmetic_of_cell row
  exact high_fit_list_over ι x u v apart n r nJ np nmax vp math _
    (fun P hP => pd P (Finset.mem_filter.mp hP).1)
    (fun P hP => pa P (Finset.mem_filter.mp hP).1)
    (fun _ hP => (Finset.mem_filter.mp hP).2)

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorIncidence

end Merged_ExteriorHighArithmetic6407
