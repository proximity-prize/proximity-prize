import ProximityPrize.SubmissionBinaryLower.Binary6407PrefixProfileBank
import ProximityPrize.SubmissionBinaryLower.Binary6407PrefixProfileCoordinates2
import ProximityPrize.SubmissionBinaryLower.PrefixProfileInputs6407
import ProximityPrize.SubmissionBinaryLower.AffineFamily6407
import ProximityPrize.SubmissionBinaryLower.StrictDensity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6407HybridP64 (A)
open B6407GridProfile B6407GridRouting B6407Table4Common B6407Table4NonK B6407Table4K
open B6407T4Rows B6407IntFarkas B6402LinearCertificate B6402PriceRows
open B6401FactorBound (G_val)
open scoped Classical BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
local notation "I" => BinaryIRSProfile.Index

noncomputable def countsOf (D : KerD45Data) : Counts :=
  ⟨D.n0,D.n1,D.n2,D.n3,D.nt,D.a0,D.a1,D.a2,D.a3,D.W_F⟩

theorem native_gap (D : KerD45Data) : (countsOf D).gap=G_val D.W_F D.k D.Az := by
  unfold Counts.gap countsOf G_val
  simp only [KerD45Data.a0,KerD45Data.a1,KerD45Data.a2,KerD45Data.a3]
  have w : wY-1=1048574 := rfl
  rw [w]
  push_cast
  ring

theorem native_density (D : KerD45Data) (cap : ∀ i,D.k i≤3) :
    B6407Density.density D.k D.Az=(D.a1:ℤ)+2*D.a2+4*D.a3+D.n2+2*D.n3 := by
  have same (i : I) : 3≤D.k i ↔ D.k i=3 := by have := cap i; omega
  unfold B6407Density.density BinaryLargeGap.fittedCount B6402OrderProfile.count
    KerD45Data.n2 KerD45Data.n3 KerD45Data.a1 KerD45Data.a2 KerD45Data.a3
  have mn (i : I) : min (D.k i) 3=D.k i := min_eq_left (cap i)
  simp only [same,mn]

theorem native_feasible (D : KerD45Data) (cap : ∀ i,D.k i≤3)
    (force : ∀ i,D.k i=3 → i∈D.Az)
    (upper : (D.W_F:ℚ)/wY≤28/5) (fits : D.Az.card≤1482749)
    (gap : G_val D.W_F D.k D.Az<20972)
    (density : 2*(D.W_F:ℤ)-6*wY+2<B6407Density.density D.k D.Az) :
    (countsOf D).feasible := by
  have n := D.n_sum_eq_N
  have aa := D.a_sum_eq_card
  have a := D.a_le_n
  have lower := D.hWF_lo
  have af := B6407UniformExclusion.affine_add B6407UniformExclusion.affineBank D
  change 11009984+3*D.n2<2*D.W_F+3*2097152 at af
  change 5242875≤D.W_F+1 at lower
  have w : wY=1048575 := rfl
  have Nval : N=2097152 := rfl
  have a3 : D.a3=D.n3 := by
    unfold KerD45Data.a3 KerD45Data.n3
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨force i (by have := cap i; omega),h⟩⟩
  have nt : D.nt=0 := by
    unfold KerD45Data.nt
    exact Finset.sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (cap i)
  have g0 : 0≤(countsOf D).gap := by
    change (0:ℤ)≤(D.W_F:ℤ)-1048574-D.a1-3*D.a2-5*D.a3+D.a0
    have b := D.a1_3a2_5a3_le
    have ww : wY≤D.W_F := by change 1048575≤D.W_F; omega
    have z := Int.ofNat_le.mpr b
    push_cast [Nat.cast_sub ww] at z
    have w₀ : (wY:ℤ)=1048575 := rfl
    rw [w₀] at z
    omega
  have gg : (countsOf D).gap≤20971 := by rw [native_gap]; omega
  have dens := native_density D cap
  rw [dens] at density
  have az := D.hAz_card
  change 1482349≤D.Az.card at az
  change D.n0+D.n1+D.n2+D.n3=2097152 ∧ _ ∧ _ ∧ _ ∧ D.a3=D.n3 ∧ D.nt=0 ∧
    1482349≤D.a0+D.a1+D.a2+D.a3 ∧ D.a0+D.a1+D.a2+D.a3≤1482749 ∧
    0≤(countsOf D).gap ∧ (countsOf D).gap≤20971 ∧
    2*(D.W_F:ℤ)-6*1048575+2≤D.a1+2*D.a2+4*D.a3+D.n2+2*D.n3 ∧
    11009985+3*D.n2≤2*D.W_F+3*2097152 ∧ 5242874≤D.W_F ∧ (D.W_F:ℚ)/1048575≤28/5
  exact ⟨by omega,a.1,a.2.1,a.2.2.1,a3,nt,by omega,by omega,g0,gg,
    by omega,by omega,by omega,upper⟩

private theorem native_point_bound (D : KerD45Data) (h : (countsOf D).feasible)
    (b : Branch) (v : Valid b) (size : 9<arity b)
    (x : Fin (arity b)→ℚ) (nn : ∀ j,0≤x j) (coords : Coordinates (countsOf D) size x)
    (ub : ∀ r∈(B6407UniformExclusion.nativeRows b).1.toList,RowValid (arity b) r ∧ RowSatLe x r)
    (eq : ∀ r∈(B6407UniformExclusion.nativeRows b).2.toList,RowValid (arity b) r ∧ RowSatEq x r)
    (p : isP0 b=true → 5*D.n2+11*1048575≤4*D.W_F+2) (s : Bool) :
    envelope D.n0 D.n1 D.n3 D.W_F s≤458 := by
  have snd : CheckedSide (arity b) (nativeSource b) s := by
    have t := bank.1 b v
    cases s
    · exact t.1
    · exact t.2
  have all : ∀ r∈(nativeSource b).toList,lhs r x≤r.bound := by
    intro r hr
    simp only [nativeSource,Array.toList_append,List.mem_append] at hr
    rcases hr with (h | h') | h''
    · exact B6407UniformExclusion.base_valid (D:=D) x ub eq _ h
    · exact common_rows_valid size _ _ coords h r h'
    · by_cases e : isP0 b=true
      · rw [if_pos e] at h''
        exact p0_rows_valid size _ _ coords (p e) r h''
      · simp [e] at h''
  exact lhs_implies_envelope size _ _ coords s (checked_le _ s snd x nn all)

private theorem escape_point_bound (D : KerD45Data) (h : (countsOf D).feasible)
    (e : EscapeUZero D) (three : 3*D.n3≤28072) (s : Bool) :
    envelope D.n0 D.n1 D.n3 D.W_F s≤458 := by
  let v := countsOf D
  have t := B6407UniformEscape.escape_affine D e
  have checked : CheckedSide 10 escapeSource s := by
    cases s
    · exact bank.2.1
    · exact bank.2.2
  exact lhs_implies_envelope (by decide) v (escapePoint v) (escapePoint_coordinates v) s
    (checked_le _ s checked _ (escapePoint_nonneg v) (escapePoint_sat v h three t))

/-- Apply the two checked affine certificates to the actual native branch.
The fit coordinates are those of the same witness used by the row proof. -/
theorem native_envelopes (D : KerD45Data) (h : (countsOf D).feasible) (three : 3*D.n3≤28072) :
    ∀ s : Bool,envelope D.n0 D.n1 D.n3 D.W_F s≤458 := by
  intro s
  rcases h with ⟨a,b,c,d,e,f,g,j,gl,k,l,m,n,z⟩
  have hf : (countsOf D).feasible := ⟨a,b,c,d,e,f,g,j,gl,k,l,m,n,z⟩
  clear a b c d e f g j k l m
  have lower : (5242874:ℚ)/1048575≤(D.W_F:ℚ)/wY := by
    change (5242874:ℚ)/1048575≤(D.W_F:ℚ)/1048575
    apply div_le_div_of_nonneg_right _ (by decide)
    exact_mod_cast n
  have upper : (D.W_F:ℚ)/wY≤28/5 := z
  have low :
      (1:ℤ)*((D.W_F:ℤ)-((wY-1:ℕ):ℤ)-((D.a1+3*D.a2+5*D.a3:ℕ):ℤ)+(D.a0:ℤ))≥(0*N:ℤ) := by
    change (0:ℤ)≤(D.W_F:ℤ)-1048574-D.a1-3*D.a2-5*D.a3+D.a0 at gl
    have w : wY-1=1048574 := rfl
    rw [one_mul,zero_mul,w]
    push_cast
    omega
  have noUpper :
      (1:ℕ)<1 → (1:ℤ)*((D.W_F:ℤ)-((wY-1:ℕ):ℤ)-((D.a1+3*D.a2+5*D.a3:ℕ):ℤ)+(D.a0:ℤ))≤(1*N:ℤ) :=
    fun h => (Nat.lt_irrefl _ h).elim
  by_cases nd : D.detM≠0
  · obtain ⟨x,nn,x0,x1,x2,x3,x4,x5,x6,x7,x8,xw,ub,eq⟩ := D.table4_det_sat_fullFits nd
      5242874 1048575 28 5 0 1 1 1 (by decide) (by decide) (by decide) (by decide) lower upper low noUpper
    exact native_point_bound D hf (.inl .det) trivial (by decide) x nn
      ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,xw⟩ ub eq (fun no => by cases no) s
  have det : D.detM=0 := by simpa using nd
  obtain ⟨p,c,b,hne,hcop,hsyz⟩ := D.exists_coprime_syzygy det
  by_cases hp : p=0
  · subst p
    have hn : c≠0 ∨ b≠0 := hne.resolve_left (not_not.mpr rfl)
    have hc := fun d hc hb => hcop d (dvd_zero d) hc hb
    have hs j : c*D.Cj j+b*D.Bj j=0 := by simpa using hsyz j
    obtain ⟨x,nn,x0,x1,x2,x3,x4,x5,x6,x7,x8,xw,ub,eq⟩ := D.table4_p0Zero_sat_fullFits hn hc hs
      5242874 1048575 28 5 0 1 1 1 (by decide) (by decide) (by decide) (by decide) lower upper low noUpper
    exact native_point_bound D hf (.inl .p0Zero) trivial (by decide) x nn
      ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,xw⟩ ub eq (fun no => by cases no) s
  by_cases hUP : p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)=0
  · exact escape_point_bound D hf ⟨p,c,b,hp,hcop,hsyz,hUP⟩ three s
  let S : KerD45Syzygy D := ⟨p,c,b,hp,hcop,hsyz,hUP⟩
  by_cases nP : S.P0≠0
  · obtain ⟨a,b,c,d,ok,x,nn,x0,x1,x2,x3,x4,x5,x6,x7,x8,xw,ub,eq⟩ := table4_p0_sat_fullFits S nP
      5242874 1048575 28 5 0 1 1 1 (by decide) (by decide) (by decide) (by decide) lower upper low noUpper
    exact native_point_bound D hf (.inl (.p0 a b c d)) ok (by change 9<23; decide) x nn
      ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,xw⟩ ub eq (fun _ => (B6407ExactP0Weight.weight S nP).1) s
  have zP : S.P0=0 := by simpa using nP
  by_cases nz : S.M21=0
  · obtain ⟨a,b,j,ok,x,nn,x0,x1,x2,x3,x4,x5,x6,x7,x8,xw,ub,eq⟩ := table4_b1c1_sat_fullFits S zP nz
      5242874 1048575 28 5 0 1 1 1 (by decide) (by decide) (by decide) (by decide) lower upper low noUpper
    exact native_point_bound D hf (.inl (.b1c1 a b j)) ok (by change 9<21; decide) x nn
      ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,xw⟩ ub eq (fun no => by cases no) s
  · obtain ⟨br,hq,ho,x,nn,x0,x1,x2,x3,x4,x5,x6,x7,x8,xw,ub,eq⟩ := table4_K_sat_fullFits S zP nz
      5242874 1048575 28 5 0 1 1 1 (by decide) (by decide) (by decide) (by decide) lower upper low noUpper
    exact native_point_bound D hf (.inr br) ⟨hq,ho⟩ (by change 9<49; decide) x nn
      ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,xw⟩ ub eq (fun no => by cases no) s

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile
