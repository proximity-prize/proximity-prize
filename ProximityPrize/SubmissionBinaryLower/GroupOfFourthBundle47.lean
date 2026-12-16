import ProximityPrize.SubmissionBinaryLower.PackOfFourthCellSums47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthChartGuard47

-- Source unit FourthPool47.lean
section UnitOfFourthPool47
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

noncomputable def points (D:KerD45Data) (S:Finset L[X]) : Finset L :=
  ((Finset.univ.image x) ∪ (resultant47 D).roots.toFinset) ∪
    (S.biUnion fun P=>((h D).eval P).roots.toFinset)

noncomputable def pool (D:KerD45Data) (S:Finset L[X]) : Finset (Option L) :=
  insert none ((points D S).image some)

noncomputable def stamp (i:I) := some (x i)
noncomputable def grid : Finset (Option L) := Finset.univ.image stamp
noncomputable def rest (D:KerD45Data) (S:Finset L[X]) := pool D S \ grid

theorem x_inj : Function.Injective x := ι.injective.comp BinaryIRSProfile.domain.injective
theorem stamp_inj : Function.Injective stamp := fun _ _ h=>x_inj (Option.some.inj h)

theorem stamp_mem (D:KerD45Data) (S:Finset L[X]) (i:I) : stamp i∈pool D S := by
  refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_)
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))

theorem grid_sub (D:KerD45Data) (S:Finset L[X]) : grid ⊆ pool D S := by
  intro u hu
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu
  exact stamp_mem _ _ i

theorem split_sum (D:KerD45Data) (S:Finset L[X]) (g:Option L→ℕ) :
    (∑k∈pool D S,g k)=(∑i,g (stamp i))+(∑k∈rest D S,g k) := by
  have eg : (∑k∈grid,g k)=∑i,g (stamp i) :=
    Finset.sum_image stamp_inj.injOn
  rw [←eg,rest,add_comm,Finset.sum_sdiff (grid_sub D S)]

noncomputable def mass (p:L[X]) (cap:ℕ) (k:Option L) : ℕ :=
  match k with
  | none => cap-p.natDegree
  | some z => rootMultiplicity z p

theorem mass_sum (D:KerD45Data) (S:Finset L[X]) (p:L[X]) (cap:ℕ)
    (bound:p.natDegree≤ cap) (inc:p.roots.toFinset⊆points D S) :
    (∑k∈pool D S,mass p cap k)=cap := by
  have no : none∉(points D S).image some := by simp
  rw [pool,Finset.sum_insert no,Finset.sum_image (show Function.Injective (some:L→ Option L) from
    fun _ _ h=>Option.some.inj h).injOn]
  change cap-p.natDegree+(∑z∈points D S,rootMultiplicity z p)=cap
  have total : (∑z∈points D S,rootMultiplicity z p)=p.natDegree := by
    simp_rw [←count_roots]
    rw [←Finset.sum_subset inc]
    · rw [Multiset.toFinset_sum_count_eq,(IsAlgClosed.splits p).natDegree_eq_card_roots]
    · intro z _ hz
      exact Multiset.count_eq_zero.mpr (fun hm=>hz (Multiset.mem_toFinset.mpr hm))
  rw [total]
  exact Nat.sub_add_cancel bound

theorem mass_r (ct:ChartNative47 D) (S:Finset L[X]) :
    (∑i,rootMultiplicity (x i) (resultant47 D))+
      (∑k∈rest D S,mass (resultant47 D) (R D) k)=R D := by
  have h0:=mass_sum D S (resultant47 D) (R D) ct.rd (fun _ hz=>
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hz))))
  rw [split_sum] at h0
  exact h0

theorem mass_h (ct:ChartNative47 D) (S:Finset L[X]) (P:L[X]) (m:Member D P) (hp:P∈S) :
    (∑i,rootMultiplicity (x i) ((h D).eval P))+
      (∑k∈rest D S,mass ((h D).eval P) (H D) k)=H D := by
  have h0:=mass_sum D S ((h D).eval P) (H D) (member_cap ct P m) (fun _ hz=>
    Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨P,hp,hz⟩)))
  rw [split_sum] at h0
  exact h0

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitOfFourthPool47

-- Source unit FourthJohnson47.lean
section UnitOfFourthJohnson47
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

theorem high_list47 (D:KerD45Data) (S : Finset (L[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY) (many : ∀ P ∈ S, 1483000 ≤ (fits D P).card) :
    S.card ≤ 3402 := by
  classical
  by_cases h0 : S.card = 0
  · omega
  have hS1 : 1 ≤ S.card := Nat.pos_of_ne_zero h0
  let m (i : I) : ℕ := (S.filter fun P => P.eval (x i) = y D i).card
  have hsum_m : ∑ i : I, m i = ∑ P ∈ S, (fits D P).card := by
    simp only [m, Sphere47.fits, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hT_ge : 1483000 * S.card ≤ ∑ i : I, m i := by
    rw [hsum_m]
    calc 1483000 * S.card = ∑ _P ∈ S, 1483000 := by simp [Nat.mul_comm]
      _ ≤ ∑ P ∈ S, (fits D P).card := Finset.sum_le_sum many
  have hpair_each (P Q : L[X]) (hP : P ∈ S) (hQ : Q ∈ S) (hne : P ≠ Q) :
      (Finset.univ.filter fun i : I => P.eval (x i) = y D i ∧
        Q.eval (x i) = y D i).card ≤ wY := by
    have hDne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hDdeg : (P - Q).natDegree ≤ wY :=
      (Polynomial.natDegree_sub_le P Q).trans (max_le (deg P hP) (deg Q hQ))
    let F := Finset.univ.filter fun i : I => P.eval (x i) = y D i ∧
      Q.eval (x i) = y D i
    have himg : F.image x ⊆ (P - Q).roots.toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have ⟨hp, hq⟩ := (Finset.mem_filter.mp hi).2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hDne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, hp, hq, sub_self]
    calc F.card = (F.image x).card :=
          (Finset.card_image_of_injective F x_inj).symm
      _ ≤ (P - Q).roots.toFinset.card := Finset.card_le_card himg
      _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
      _ ≤ (P - Q).natDegree := Polynomial.card_roots' _
      _ ≤ wY := hDdeg
  have hpair_sum : ∑ i : I, m i * (m i - 1) ≤ S.card * (S.card - 1) * wY := by
    let offDiag := S.offDiag
    have h1 (i : I) : m i * (m i - 1) =
        (offDiag.filter fun pq => pq.1.eval (x i) = y D i ∧
          pq.2.eval (x i) = y D i).card := by
      let Fi := S.filter fun P => P.eval (x i) = y D i
      have hcard : Fi.offDiag.card = m i * m i - m i := Finset.offDiag_card (s := Fi)
      have heq : Fi.offDiag = offDiag.filter fun pq =>
          pq.1.eval (x i) = y D i ∧ pq.2.eval (x i) = y D i := by
        ext ⟨P, Q⟩
        simp only [Fi, offDiag, Finset.mem_offDiag, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hP, hp⟩, ⟨hQ, hq⟩, hne⟩; exact ⟨⟨hP, hQ, hne⟩, hp, hq⟩
        · rintro ⟨⟨hP, hQ, hne⟩, hp, hq⟩; exact ⟨⟨hP, hp⟩, ⟨hQ, hq⟩, hne⟩
      rw [← heq, hcard, Nat.mul_sub_one]
    simp_rw [h1]
    have hswap : (∑ i : I, (offDiag.filter fun pq =>
          pq.1.eval (x i) = y D i ∧ pq.2.eval (x i) = y D i).card) =
        ∑ pq ∈ offDiag, (Finset.univ.filter fun i : I =>
          pq.1.eval (x i) = y D i ∧ pq.2.eval (x i) = y D i).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    rw [hswap]
    calc ∑ pq ∈ offDiag, (Finset.univ.filter fun i : I =>
            pq.1.eval (x i) = y D i ∧ pq.2.eval (x i) = y D i).card
        ≤ ∑ _pq ∈ offDiag, wY := Finset.sum_le_sum fun pq hpq => by
          obtain ⟨h1', h2', hne⟩ := Finset.mem_offDiag.mp hpq
          exact hpair_each pq.1 pq.2 h1' h2' hne
      _ = offDiag.card * wY := by simp
      _ = S.card * (S.card - 1) * wY := by rw [Finset.offDiag_card (s := S), Nat.mul_sub_one]
  have hCS : ((∑ i : I, (m i : ℤ)) ^ 2) ≤ (Fintype.card I : ℤ) * ∑ i : I, (m i : ℤ) ^ 2 := by
    simpa only [Finset.card_univ,one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) (fun _ => (1:ℤ)) (fun i => (m i:ℤ))
  have hsq (i : I) : (m i : ℤ) ^ 2 = ((m i * (m i - 1) : ℕ) : ℤ) + (m i : ℤ) := by
    cases hmi : m i with
    | zero => simp
    | succ k => push_cast; ring
  have hsum_sq : ∑ i : I, (m i : ℤ) ^ 2 =
      ((∑ i : I, m i * (m i - 1) : ℕ) : ℤ) + (∑ i : I, (m i : ℤ)) := by
    simp_rw [hsq, Finset.sum_add_distrib, Nat.cast_sum]
  rw [hsum_sq, BinaryIRSProfile.card_index] at hCS
  let T : ℤ := ∑ i : I, (m i : ℤ)
  let numLabels : ℤ := (S.card : ℤ)
  have hCS' : T ^ 2 ≤ 2097152 * (((∑ i : I, m i * (m i - 1) : ℕ) : ℤ) + T) := by
    simpa only [T, Nat.cast_ofNat] using hCS
  have hT_geZ : 1483000 * numLabels ≤ T := by
    have h1 : ((1483000 * S.card : ℕ) : ℤ) ≤ ((∑ i : I, m i : ℕ) : ℤ) := by exact_mod_cast hT_ge
    simpa only [T, numLabels, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using h1
  have hpairZ : ((∑ i : I, m i * (m i - 1) : ℕ) : ℤ) ≤ numLabels * (numLabels - 1) * 1048575 := by
    have h1 : ((∑ i : I, m i * (m i - 1) : ℕ) : ℤ) ≤ ((S.card * (S.card - 1) * wY : ℕ) : ℤ) := by
      exact_mod_cast hpair_sum
    have hsub : ((S.card - 1 : ℕ) : ℤ) = numLabels - 1 := by dsimp [numLabels]; omega
    have h2 : ((S.card * (S.card - 1) * wY : ℕ) : ℤ) = numLabels * (numLabels - 1) * 1048575 := by
      push_cast [wY]; rw [hsub]
    exact h1.trans_eq h2
  have hLZ : 1 ≤ numLabels := by dsimp [numLabels]; exact_mod_cast hS1
  have hmono : (1483000 * numLabels) ^ 2 - 2097152 * (1483000 * numLabels) ≤ T ^ 2 - 2097152 * T := by
    have hdiff : T ^ 2 - 2097152 * T - ((1483000 * numLabels) ^ 2 - 2097152 * (1483000 * numLabels)) =
        (T - 1483000 * numLabels) * (T + 1483000 * numLabels - 2097152) := by ring
    have hpos1 : 0 ≤ T - 1483000 * numLabels := by linarith only [hT_geZ]
    have hpos2 : 0 ≤ T + 1483000 * numLabels - 2097152 := by linarith only [hT_geZ, hLZ]
    nlinarith only [hdiff, hpos1, hpos2]
  have hquad : (1483000 * numLabels) ^ 2 - 2097152 * (1483000 * numLabels) ≤ 2097152 * (numLabels * (numLabels - 1) * 1048575) := by
    linarith only [hCS', hpairZ, hmono]
  have hfin : numLabels ≤ 3402 := by nlinarith only [hquad, hLZ]
  dsimp [numLabels] at hfin
  exact_mod_cast hfin


end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitOfFourthJohnson47

-- Source unit FourthBundle47.lean
section UnitOfFourthBundle47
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

structure Outside (D:KerD45Data) (k:Option L) (d:Deck L) : Prop where
  spend : d.cost≤9425^2*mass (resultant47 D) (R D) k
  earn : ∀P:L[X], Member D P →
    9425*mass ((h D).eval P) (H D) k≤ d.reward (read P k) ∧
    d.count (read P k)≤ mass ((h D).eval P) (H D) k

theorem outside47 (ct:ChartNative47 D) (k:Option L) : ∃d,Outside D k d := by
  cases k with
  | none =>
    have lo:=D.hWF_lo
    norm_num [wY] at lo
    obtain ⟨d,c,r⟩:=infinity_deck47 (H D) 1048575 D.W_F (H D) (R D)
      (f D) (h D) (by decide) (by unfold H;omega) (by unfold R H;omega)
      ct.fc ct.hc.le ct.fw ct.hw ct.rn ct.rd ct.inf
    refine ⟨d,c,?_⟩
    rintro P ⟨dp,hn,eq⟩
    exact r P dp hn eq (Nat.sub_le _ _)
  | some z =>
    obtain ⟨d,c,r⟩:=outside_deck47 (H D) (f D) (h D) z ct.fc ct.hc (ct.prim z) ct.rn
    exact ⟨d,c,fun P hp=>r P hp.2.1 hp.2.2 (mult_cap ct P hp z)⟩

structure Bundle (D:KerD45Data) where
  d : Option L→ Deck L
  c : Option L→ℕ
  cell : ∀i,Cell D i (d (stamp i)) (c (stamp i))
  outside : ∀k∉grid,Outside D k (d k)

theorem bundle47 (ct:ChartNative47 D) (exc:ExceptionReady47 D) (cap:∀i,D.k i≤3) :
    Nonempty (Bundle D) := by
  have every (k:Option L) : ∃d c,(∀i,stamp i=k→ Cell D i d c) ∧ (k∉grid→ Outside D k d) := by
    by_cases h:k∈grid
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨d,c,u⟩:=cells47 ct exc cap i
      refine ⟨d,c,?_,fun n=>(n h).elim⟩
      intro j eq
      obtain rfl:=stamp_inj eq
      exact u
    · obtain ⟨d,g⟩:=outside47 ct k
      refine ⟨d,0,?_,fun _=>g⟩
      rintro i rfl
      exact (h (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
  choose d c cell out using every
  exact ⟨⟨d,c,fun i=>cell _ i rfl,out⟩⟩

namespace Bundle

variable (b:Bundle D) (S:Finset L[X])

noncomputable def fee := ∑i,b.c (stamp i)

theorem spend (ct:ChartNative47 D) :
    bank (pool D S) b.d+3104700318*D.n0+1065256734*D.n1 ≤
    9425^2*R D+3997485086*2097152+3426426789*D.n3+7000000*err D+200000*b.fee := by
  have gr:=cell_cost47 _ _ b.cell
  have ot:=Finset.sum_le_sum (s:=rest D S) (fun k hk=>(b.outside k (Finset.mem_sdiff.mp hk).2).spend)
  rw [←Finset.mul_sum] at ot
  have tot:=mass_r ct S
  unfold bank fee
  rw [split_sum]
  omega

theorem earn (ct:ChartNative47 D) (P:L[X]) (m:Member D P) (hp:P∈S) :
    9425*H D+42256*(fits D P).card+10619*D.n3+b.fee ≤ gain (pool D S) b.d P ∧
    hits (pool D S) b.d P+2*(fits D P).card≤ H D+4*(D.n0+D.n1+err D) := by
  obtain ⟨g,c⟩:=cell_gain47 ct _ _ b.cell P m
  have aux (k:Option L) (hk:k∈rest D S):=(b.outside k (Finset.mem_sdiff.mp hk).2).earn P m
  have og:=Finset.sum_le_sum (s:=rest D S) (fun k hk=>(aux k hk).1)
  have oc:=Finset.sum_le_sum (s:=rest D S) (fun k hk=>(aux k hk).2)
  rw [←Finset.mul_sum] at og
  have tot:=mass_h ct S P m hp
  unfold gain hits fee
  rw [split_sum,split_sum]
  simp only [stamp,read] at g c og oc ⊢
  omega

end Bundle

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitOfFourthBundle47

-- Source unit FourthChartBasic47.lean
section UnitOfFourthChartBasic47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

open B6401QuotInterp B6402HardFactor B6407NativeLabelAssembly
open B6401Params (wY)
namespace N47
variable {u₀ u₁:I→ K} {q:ℕ} {g:Model u₀ u₁ q}
variable {z:K} {P:K[X]} {A:Finset I} (d:NativeAt g z P A)

theorem slope47 : d.D.F.natDegree≤1 := by
  rw [d.contact]
  exact natDegree_map_le.trans g.slope.le

theorem shape47 : d.D.F=C d.D.f0+C d.D.f1*X := by
  apply Polynomial.ext
  intro j
  rcases j with _|⟨j⟩
  · simp [KerD45Data.f0,KerD45Data.f1]
  rcases j with _|⟨j⟩
  · simp [KerD45Data.f0,KerD45Data.f1,coeff_mul_X]
  rw [coeff_eq_zero_of_natDegree_lt ((slope47 d).trans_lt (by omega))]
  simp [coeff_mul_X]

theorem mapped47 (k j : ℕ) :
    (((g.F.coeff k).coeff j).map (spec47 z)) =
      ((d.D.F.coeff k).coeff j).map ι := by
  rw [d.contact]
  simp only [evalZContact,coeff_map,coe_mapRingHom,Polynomial.map_map]
  rfl

theorem allPrim47 (clean:Clean g z) (v:L) :
    residue (shiftBi v 0 (f d.D))≠0 ∨ residue (shiftBi v 0 (h d.D))≠0 := by
  by_contra! e
  have zero (r : BiPoly K) (hr:residue (shiftBi v 0 (r.map (mapRingHom ι)))=0)
      (j:ℕ) : ((r.coeff j).map ι).eval v=0 := by
    rw [shifted_fibre] at hr
    have hr' : (r.map (mapRingHom ι)).map (evalRingHom v) = 0 := by simpa using hr
    have ce : ((r.map (mapRingHom ι)).map (evalRingHom v)).coeff j=(0:L[X]).coeff j :=
      congrArg (fun t:L[X] => t.coeff j) hr'
    rw [coeff_map,coeff_map,coeff_zero] at ce
    exact ce
  apply clean.1 v
  intro k j
  rw [mapped47 d]
  rcases k with _|⟨k⟩
  · simpa only [KerD45Data.f0] using zero _ e.1 j
  rcases k with _|⟨k⟩
  · simpa only [KerD45Data.f1] using zero _ e.2 j
  rw [coeff_eq_zero_of_natDegree_lt ((slope47 d).trans_lt (by omega))]
  simp

theorem primitive47 {D:KerD45Data}
    (prim:∀v:L, residue (shiftBi v 0 (f D))≠0 ∨ residue (shiftBi v 0 (h D))≠0)
    (i:I) (hv:residue (sh D i)=0) : residue (sf D i)≠0 := by
  intro fv
  have both := prim (x i)
  unfold sf at fv
  unfold sh at hv
  rw [shifted_fibre] at fv hv
  rw [shifted_fibre,shifted_fibre] at both
  have ze := (taylorEquiv (y D i)).injective (by simpa using fv)
  have zh := (taylorEquiv (y D i)).injective (by simpa using hv)
  exact both.elim (fun v => v (by simp [ze])) (fun v => v (by simp [zh]))


theorem capped47 (clean:Clean g z) :
    WeightedCap 1048575 d.D.W_F (f d.D) ∧ WeightedCap 1048575 (H d.D) (h d.D) ∧
    (residue (infinityChart 1048575 d.D.W_F (f d.D))≠0 ∨ residue (infinityChart 1048575 (H d.D) (h d.D))≠0) := by
  have eq : wdeg wY d.D.F=d.D.W_F := by rw [d.contact,d.weight]; exact clean.2
  have lo : 5242874 ≤ d.D.W_F := by
    have := d.D.hWF_lo
    unfold wY at this
    omega
  have bound (k j:ℕ) (nz: (d.D.F.coeff k).coeff j ≠ 0) :
      ((d.D.F.coeff k).coeff j).natDegree+j*1048575+k*1048574 ≤ d.D.W_F :=
    (wdeg_le_iff _ _ _).mp eq.le k j _ (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr nz)
  have fCap : WeightedCap 1048575 d.D.W_F (f d.D) := by
    intro j n
    unfold f KerD45Data.f0 at n ⊢
    rw [coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] at n
    rw [coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective]
    simpa only [zero_mul,add_zero] using bound 0 j n
  have hCap : WeightedCap 1048575 (H d.D) (h d.D) := by
    intro j n
    unfold h KerD45Data.f1 at n ⊢
    rw [coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] at n
    rw [coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective]
    exact Nat.le_sub_of_add_le (by simpa only [one_mul] using bound 1 j n)
  refine ⟨fCap,hCap,?_⟩
  have top : ∃k j i:ℕ, ((d.D.F.coeff k).coeff j).coeff i≠0 ∧ i+j*wY+k*(wY-1)=d.D.W_F := by
    by_contra! no
    have d' : wdeg wY d.D.F ≤ d.D.W_F-1 := by
      apply (wdeg_le_iff _ _ _).mpr
      intro k j i n
      have := (wdeg_le_iff _ _ _).mp eq.le k j i n
      have := no k j i n
      omega
    rw [eq] at d'
    omega
  obtain ⟨k,j,i,n,e⟩ := top
  have kk : k≤1 := (le_natDegree_of_ne_zero (p:=d.D.F) (n:=k)
    (fun z => n (by rw [z,coeff_zero,coeff_zero]))).trans (slope47 d)
  have nz : (d.D.F.coeff k).coeff j ≠ 0 := fun p => n (by rw [p,coeff_zero])
  have lower := le_natDegree_of_ne_zero n
  have upper := bound k j nz
  unfold wY at e
  have exact' : ((d.D.F.coeff k).coeff j).natDegree+j*1048575+k*1048574=d.D.W_F := by omega
  rcases Nat.eq_zero_or_pos k with kz|kp
  · subst k
    left
    apply infinity_cap_primitive
    refine ⟨j,?_,?_⟩
    · simpa only [f,KerD45Data.f0,coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] using nz
    · simpa only [f,KerD45Data.f0,coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective,zero_mul,add_zero] using exact'
  · have ko : k=1 := by omega
    subst k
    right
    apply infinity_cap_primitive
    refine ⟨j,?_,?_⟩
    · simpa only [h,KerD45Data.f1,coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] using nz
    · simp only [h,KerD45Data.f1,coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective,H]
      omega


theorem sizeMap47 (D:KerD45Data) :
    (f D).natDegree≤5 ∧ (h D).natDegree=4 ∧ resultant (f D) (h D) 5 4≠0 ∧
    (resultant (f D) (h D) 5 4).natDegree≤ R D := by
  have inj : Function.Injective (mapRingHom ι) := Polynomial.map_injective ι ι.injective
  unfold f h
  rw [resultant_map_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective,
    natDegree_map_eq_of_injective ι.injective,natDegree_map_eq_of_injective inj,
    natDegree_map_eq_of_injective inj]
  refine ⟨D.f0_natDegree_le,D.f1_natDegree_eq,D.ResY_ne_zero,?_⟩
  apply D.natDegree_ResY_le.trans
  have l := D.hWF_lo
  unfold R H
  unfold wY at *
  omega

end N47
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthChartBasic47

-- Source unit FourthChartParity47.lean
section UnitOfFourthChartParity47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

namespace N47
variable (D:KerD45Data) (i:I)

theorem shiftDerivative47 (v w:K) (j:ℕ) :
    (shiftBi v w D.f0).coeff (2*j+1) = ((shiftBi v w D.f1).coeff (2*j)).derivative ∧
    ((shiftBi v w D.f0).coeff (2*j)).derivative=0 := by
  rw [D.shiftBi_f0_eq,D.shiftBi_f1_eq,finsetSum_coeff,finsetSum_coeff,finsetSum_coeff,
    derivative_sum,derivative_sum]
  constructor
  · apply Finset.sum_congr rfl
    intro k _
    rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
        if_neg (by omega : 2*j+1≠2*k.val),zero_add]
    by_cases eq : j=k.val
    · simp [eq,derivative_add,derivative_mul,derivative_comp_X_sq_char2]
    · rw [if_neg (by omega),if_neg (by omega)]
      simp
  · apply Finset.sum_eq_zero
    intro k _
    rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega : 2*j≠2*k.val+1),add_zero]
    split <;> simp [derivative_comp_X_sq_char2]

theorem sfMap : sf D i=(shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0).map (mapRingHom ι) :=
  (map_shiftBi _ _ _ _).symm

theorem shMap : sh D i=(shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).map (mapRingHom ι) :=
  (map_shiftBi _ _ _ _).symm

theorem hParity47 (j:ℕ) (odd:j%2=1) : (sh D i).coeff j=0 := by
  rw [shMap,coeff_map,native_shift_slope_parity D i j odd,map_zero]

theorem fParity47 (a b:ℕ) (oa:a%2=1) (ob:b%2=1) :
    ((sf D i).coeff b).coeff a=0 := by
  rw [sfMap,coeff_map,coe_mapRingHom,coeff_map,native_shift_constant_parity D i a b oa ob,map_zero]

theorem fDerivative47 (j:ℕ) : (sf D i).coeff (2*j+1)=((sh D i).coeff (2*j)).derivative ∧
    ((sf D i).coeff (2*j)).derivative=0 := by
  have t := shiftDerivative47 D (BinaryIRSProfile.domain i) (D.y i) j
  rw [sfMap,shMap]
  simp only [coeff_map,coe_mapRingHom,derivative_map,t.1,t.2,Polynomial.map_zero,and_self]

theorem ordLift47 (p:BiPoly K) (m:ℕ) :
    OrdinaryOrder (p.map (mapRingHom ι)) m ↔ OrdinaryOrder p m := by
  simp only [OrdinaryOrder,coeff_map,coe_mapRingHom,map_eq_zero_iff ι ι.injective]

theorem correctedMap47 (p q:BiPoly K) :
    corrected (p.map (mapRingHom ι)) (q.map (mapRingHom ι))=
      (corrected p q).map (mapRingHom ι) := by
  simp [corrected]

theorem resMap47 (p:BiPoly K) :
    residue (p.map (mapRingHom ι))=(residue p).map ι := by
  unfold residue
  rw [Polynomial.map_map,Polynomial.map_map]
  congr 1
  apply RingHom.ext
  intro t
  change (t.map ι).eval 0=ι (t.eval 0)
  rw [←Polynomial.eval_map_apply,map_zero]

theorem thirdBase47 (D : KerD45Data) (i : I) (three : D.k i=3)
    (both:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let sf := shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0
    let sh := shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1
    residue sh=0 ∧ (sf.coeff 5).coeff 0≠0 ∧
      residue sf=C ((sf.coeff 5).coeff 0)*X^5 := by
  intro sf sh
  have raw := D.local_biMult_f0_f1 i
  have h1 (a b : ℕ) (ab : a+b<5) : (sh.coeff b).coeff a=0 :=
    raw.2 a b (by rw [three]; exact ab)
  have f0 (a b : ℕ) (ab : a+b<5) : (sf.coeff b).coeff a=0 :=
    raw.1 a b (by rw [three]; exact ab)
  have hcap : sh.natDegree≤4 := (shift_degree _ _ _).le.trans D.f1_natDegree_eq.le
  have fcap : sf.natDegree≤5 := (shift_degree _ _ _).le.trans D.f0_natDegree_le
  have zero : residue sh=0 := by
    apply Polynomial.ext
    intro j
    rw [residue,coeff_map,coeff_zero]
    change (sh.coeff j).eval 0=0
    by_cases jsmall : j<5
    · rw [←coeff_zero_eq_eval_zero,h1 0 j (by omega)]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
  have fs : residue sf≠0 := by
    intro e
    have h := zero
    unfold sf at e
    unfold sh at h
    rw [shifted_fibre] at e h
    have ze := (taylorEquiv (D.y i)).injective (by simpa using e)
    have zh := (taylorEquiv (D.y i)).injective (by simpa using h)
    exact both.elim (fun v => v ze) (fun v => v zh)
  have sz : (sf.coeff 5).coeff 0≠0 := by
    intro s0
    apply fs
    apply Polynomial.ext
    intro j
    rw [residue,coeff_map,coeff_zero]
    change (sf.coeff j).eval 0=0
    by_cases h5 : j=5
    · rwa [h5,←coeff_zero_eq_eval_zero]
    by_cases under : j<5
    · rw [←coeff_zero_eq_eval_zero,f0 0 j (by omega)]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
  refine ⟨zero,sz,?_⟩
  apply Polynomial.ext
  intro j
  rw [residue,coeff_map,coeff_C_mul_X_pow]
  change (sf.coeff j).eval 0=_
  rw [←coeff_zero_eq_eval_zero]
  split_ifs with eq
  · rw [eq]
  · by_cases under : j<5
    · exact f0 0 j (by omega)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : sf.natDegree< j),coeff_zero]


theorem thirds47 (three:D.k i=3)
    (both:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    (OrdinaryOrder (sh D i) 5 ∧ ¬OrdinaryOrder (sh D i) 6 ∧
      OrdinaryOrder (corrected (sf D i) (sh D i)) 7) ∧
    ∀P:L[X], (f D).eval P=(h D).eval P*P.derivative →
      P.eval (x i)=y D i := by
  obtain ⟨zero,sz,mono⟩ := thirdBase47 D i three both
  constructor
  · rw [sfMap,shMap,correctedMap47,ordLift47,ordLift47,ordLift47]
    exact native_third_orders D i three sz
  intro P gp
  let r := taylor (x i) P - C (y D i)
  have he : (residue (sh D i)).eval (r.eval 0)=((h D).eval P).eval (x i) := by
    rw [←eval_residue]
    unfold sh r
    rw [shifted_eval,taylor_eval,zero_add]
  have fe : (residue (sf D i)).eval (r.eval 0)=((f D).eval P).eval (x i) := by
    rw [←eval_residue]
    unfold sf r
    rw [shifted_eval,taylor_eval,zero_add]
  rw [shMap,resMap47,zero,Polynomial.map_zero,eval_zero] at he
  rw [sfMap,resMap47,mono,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_X,eval_mul,eval_C,eval_pow,eval_X,gp,eval_mul,←he,zero_mul] at fe
  have v := (mul_eq_zero.mp fe).resolve_left ((map_ne_zero_iff ι ι.injective).mpr sz)
  apply sub_eq_zero.mp
  have vr : r.eval 0 = 0 := by by_contra hn; exact pow_ne_zero 5 hn v
  simpa [r,taylor_eval] using vr

end N47
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthChartParity47

-- Source unit FourthChartReady47.lean
section UnitOfFourthChartReady47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

open B6401QuotInterp B6402HardFactor B6407NativeLabelAssembly
namespace N47
variable {u₀ u₁:I→ K} {q:ℕ} {g:Model u₀ u₁ q}
variable {z:K} {P:K[X]} {A:Finset I} (d:NativeAt g z P A) (i:I)

theorem lowEnds47 :
    ¬OrdinaryOrder (sf d.D i) (2*d.D.k i+1) ∨ ¬OrdinaryOrder (sh d.D i) (2*d.D.k i+1) := by
  rw [sfMap,shMap,ordLift47,ordLift47]
  by_contra! h
  apply d.exactOrder i
  exact native_order_converse _ _ d.D.f_coord _ _ (by simpa only [KerD45Data.F] using shape47 d) h.1 h.2

theorem lowSite47 :
    ∃m:ℕ, (m=2*d.D.k i-1 ∨ m=2*d.D.k i) ∧
    OrdinaryOrder (sf d.D i) m ∧ OrdinaryOrder (sh d.D i) m ∧
    (¬OrdinaryOrder (sf d.D i) (m+1) ∨ ¬OrdinaryOrder (sh d.D i) (m+1)) := by
  by_cases z : d.D.k i=0
  · have u := lowEnds47 d i
    rw [z] at u
    exact ⟨0,Or.inr (by omega),fun _ _ lt => (Nat.not_lt_zero _ lt).elim,
      fun _ _ lt => (Nat.not_lt_zero _ lt).elim,u⟩
  obtain ⟨m,shape,fo,ho,exactm⟩ :=
    raw_common_order d.D i (shape47 d) (d.exactOrder i) (by omega)
  refine ⟨m,shape,?_⟩
  rw [sfMap,shMap,ordLift47,ordLift47,ordLift47,ordLift47]
  exact ⟨fo,ho,exactm⟩

theorem twoSite47 (two:d.D.k i=2) : residue (sh d.D i)=monomial 4 (a d.D i) ∧
    OrdinaryOrder (sf d.D i) 3 ∧ OrdinaryOrder (sh d.D i) 3 ∧
    OrdinaryOrder (corrected (sf d.D i) (sh d.D i)) 5 ∧
    (¬OrdinaryOrder (sf d.D i) 5 ∨ ¬OrdinaryOrder (sh d.D i) 5) := by
  have ex := lowEnds47 d i
  rw [two] at ex
  refine ⟨?_,?_,?_,?_,ex⟩
  · rw [shMap,resMap47,residue,native_slope_fibre d.D i two,Polynomial.map_monomial]
  · rw [sfMap,ordLift47]
    exact fun a b lt => (d.D.local_biMult_f0_f1 i).1 a b (by rw [two]; exact lt)
  · rw [shMap,ordLift47]
    exact fun a b lt => (d.D.local_biMult_f0_f1 i).2 a b (by rw [two]; exact lt)
  · rw [sfMap,shMap,correctedMap47,ordLift47]
    exact corrected_order_of_native d.D i two

theorem chart47 (clean:Clean g z) : ChartNative47 d.D := by
  obtain ⟨fc,hc,rn,rd⟩ := sizeMap47 d.D
  obtain ⟨fw,hw,infi⟩ := capped47 d clean
  have prim := allPrim47 d clean
  exact ⟨fc,hc,rn,rd,fw,hw,infi,prim,fun i _=>lowSite47 d i,hParity47 d.D,
    fParity47 d.D, twoSite47 d, primitive47 prim,fun i j => (fDerivative47 d.D i j).1,
    fun i j => (fDerivative47 d.D i j).2,
    fun i hi => (thirds47 d.D i hi (d.primitiveFibre i)).1,
    fun i hi => (thirds47 d.D i hi (d.primitiveFibre i)).2⟩
end N47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthChartReady47
