import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGClose47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthSquareR47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGHard47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbFibre47
import ProximityPrize.SubmissionBinaryLower.FourthAbTriple52
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVWidth47
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)
section
private theorem split_four47 (x : Fin 4 → K[X]) :
    ∏i,x i=x 0*x 1*(x 2*x 3) := by
  rw [Fin.prod_univ_four];ring

theorem cramer_both (M : Matrix (Fin 4) (Fin 4) K[X]) (k : Fin 4 → K[X])
    (a b : K[X]) (d0 : ∀ i,a∣M i 0) (d1 : ∀ i,a∣M i 1)
    (d2 : ∀ i,b∣M i 2) (d3 : ∀ i,b∣M i 3) (j : Fin 4) :
    a*b∣M.cramer k j := by
  rw [Matrix.cramer_apply,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [split_four47]
  apply mul_dvd_mul
  · by_cases h : j=0
    · have h1 : (1:Fin 4)≠j := by rw [h];decide
      rw [Matrix.updateCol_ne h1]
      exact dvd_mul_of_dvd_right (d1 _) _
    rw [Matrix.updateCol_ne (Ne.symm h)]
    exact dvd_mul_of_dvd_left (d0 _) _
  · by_cases h : j=2
    · have h3 : (3:Fin 4)≠j := by rw [h];decide
      rw [Matrix.updateCol_ne h3]
      exact dvd_mul_of_dvd_right (d3 _) _
    rw [Matrix.updateCol_ne (Ne.symm h)]
    exact dvd_mul_of_dvd_left (d2 _) _

theorem det_both (M : Matrix (Fin 4) (Fin 4) K[X])
    (a b : K[X]) (d0 : ∀ i,a∣M i 0) (d1 : ∀ i,a∣M i 1)
    (d2 : ∀ i,b∣M i 2) (_d3 : ∀ i,b∣M i 3) :
    a^2*b∣M.det := by
  rw [Matrix.det_apply',pow_two]
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [split_four47]
  exact mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (dvd_mul_of_dvd_left (d2 _) _)

theorem det_extra (pr : s.Prim) {d : K[X]} (de : d∣s.D) (du : ∀i,d∣s.u i)
    (M : Matrix (Fin 4) (Fin 4) K[X]) (B P : K[X])
    (rows : ∀i,∃z∈S,M i=f.row z ∧ d∣f.a z ∧ B∣f.b z ∧ P∣f.a z)
    (cp : IsCoprime (s.D*d) P) : s.D*d*B*P^2∣M.det := by
  choose z hz e using rows
  have d0 (i : Fin 4) : d∣M i 0 := by rw [(e i).1];exact (e i).2.1
  have d1 (i : Fin 4) : d∣M i 1 := by rw [(e i).1];exact dvd_mul_of_dvd_right (e i).2.1 (C ((z i)^q)^4)
  have p0 (i : Fin 4) : P∣M i 0 := by rw [(e i).1];exact (e i).2.2.2
  have p1 (i : Fin 4) : P∣M i 1 := by rw [(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.2 (C ((z i)^q)^4)
  have b2 (i : Fin 4) : B∣M i 2 := by rw [(e i).1];exact (e i).2.2.1
  have b3 (i : Fin 4) : B∣M i 3 := by rw [(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.1 (C ((z i)^q)^2)
  obtain ⟨r,re⟩ := det_both M P B p0 p1 b2 b3
  by_cases bn : B=0
  · simp [bn,re]
  let E := P^2*r
  have me : M.det=B*E := by rw [re];unfold E;ring
  have ex (i : Fin 4) : s.D∣M i ⬝ᵥ s.localV := by rw [(e i).1];exact s.local_dvd _ (hz i)
  choose k sol using ex
  have dv (j : Fin 4) : s.D*d∣E*s.localV j := by
    obtain ⟨x,xe⟩ := cramer_both M k d B d0 d1 b2 b3 j
    have eq := cramer_value M k s.localV s.D sol j
    rw [me,xe] at eq
    refine ⟨x,?_⟩
    apply mul_left_cancel₀ bn
    linear_combination eq
  have div : s.D*d∣E := by
    apply s.clear_denom_times pr de du
    · intro i; fin_cases i
      · exact (dvd_mul_right _ _).trans (dv 2)
      · exact (dvd_mul_right _ _).trans (dv 3)
    · intro i; fin_cases i
      · exact dv 0
      · exact dv 1
  have dr : s.D*d∣r := (cp.pow_right (n:=2)).dvd_of_dvd_mul_left div
  rw [re,show s.D*d*B*P^2=P^2*B*(s.D*d) by ring]
  exact mul_dvd_mul_left _ dr

end
section
def Square.DetCovered {s:f.Span47} (g : s.Square) (U : Finset K) : Prop :=
  ∀ M:Matrix (Fin 4) (Fin 4) K[X], (∀i,∃z∈U,M i=f.row z) →
    ∀ B P:K[X], (∀z∈U,B∣f.b z) → (∀z∈U,P∣f.a z) → IsCoprime g.t P → g.t^2*B*P^2∣M.det

theorem primitiveSquare (hq : q=1∨q=2) (hs : 10000000000≤ S.card)
    (flat : ∀i,s.T i=0) :
    (∃U:Finset K,∃sub:U⊆S,500000000≤ U.card ∧ (f.restrict sub).Dependent) ∨
    ∃s':f.Span47,∃g:s'.Square,∃U⊆S,9000000000≤ U.card ∧ g.DetCovered U := by
  obtain ⟨r,rf,rp⟩ := s.primitive flat
  obtain ⟨d,k,dn,eq,du⟩ := r.flat_factor rf
  have de : d∣r.D := ⟨_,eq⟩
  obtain ⟨U,sub,large,da⟩ := r.clean_rows rp hq dn de du
  by_cases e : (f.restrict sub).Dependent
  · have := (natDegree_le_of_dvd de r.dn).trans r.dd
    exact Or.inl ⟨U,sub,by omega,e⟩
  right
  obtain ⟨A,an,rows⟩ := (f.restrict sub).select_rows e
  have full (i : Fin 4) : ∃z∈S,A i=f.row z ∧ d∣f.a z := by
    obtain ⟨z,hz,g⟩ := rows i
    exact ⟨z,sub hz,g,da z hz⟩
  have dv := r.det_cover rp de du A full
  have bd := r.det_bounds A an (fun i => by
    obtain ⟨z,hz,g,_⟩ := full i
    exact ⟨z,hz,g⟩) dv
  let t : f.Span47 :=
    ⟨r.D*d,mul_ne_zero r.dn dn,bd.1,fun i => d*r.U i,fun i => d*r.V i,
     fun i => d*r.u i,fun i => d*r.v i,bd.2.1,bd.2.2.1,bd.2.2.2.1,bd.2.2.2.2,
     fun i => by rw [r.ui];ring,fun i => by rw [r.vi];ring⟩
  have td : t.D=(d*k)^2 := by change r.D*d=_;rw [eq];ring
  have tf (i : Fin 2) : t.T i=0 := by
    change (r.D*d*(d*r.u i)).derivative=0
    have h : (r.D*r.u i).derivative=0 := rf i
    rw [show r.D*d*(d*r.u i)=d^2*(r.D*r.u i) by ring,derivative_mul,
         derivative_square,h,zero_mul,mul_zero,zero_add]

  obtain ⟨g⟩ := t.square_of_flat (d*k) td tf
  have deg := (natDegree_le_of_dvd de r.dn).trans r.dd
  refine ⟨t,g,U,sub,by omega,?_⟩
  intro M hm B P b p cp
  have cp0 : IsCoprime (r.D*d) P := by
    change IsCoprime t.D P
    rw [g.dn]
    exact cp.pow_left
  rw [←g.dn]
  refine r.det_extra rp de du M B P ?_ cp0
  intro i
  obtain ⟨z,hz,h⟩ := hm i
  exact ⟨z,sub hz,h,da z hz,b z hz,p z hz⟩

end
section
variable {F:Type*} [Field F] [CharP F 2]
theorem Param47.select_v4roots {u : K→ K[X]} {i : ℕ} {T:Finset K} (ι : K →+* F) (hu : Param47 S i u) (sub : T⊆S) (ne : T.Nonempty)
    (n : ∀z∈T,u z≠0) (p : K[X]) :
    ∃ U⊆T, T.card≤ U.card+p.natDegree*i ∧ ∀z∈U,∀w∈U,∀x∈(p.map ι).roots.toFinset,
      rootMultiplicity x ((u z).map ι)=rootMultiplicity x ((u w).map ι) := by
  have roots47_count (p : K[X]) : (p.map ι).roots.toFinset.card≤ p.natDegree := by
    apply (Multiset.toFinset_card_le _).trans
    exact (card_roots' _).trans (natDegree_map ι).le
  let d (x : F) (z : K) := rootMultiplicity x ((u z).map ι)
  choose h hmem hmin using fun x : F => Finset.exists_min_image T (d x) ne
  let V (x : F) := T.filter fun z => d x (h x) < d x z
  have bd (x : F) : (V x).card≤ i := by
    by_contra! m
    have vs : V x⊆S := (Finset.filter_subset _ _).trans sub
    have k : d x (h x)+1≤ d x (h x) := by
      apply (le_rootMultiplicity_iff (map_ne_zero (n _ (hmem x)))).mpr
      conv_rhs => rw [hu.interpolate vs m _ (sub (hmem x)),Polynomial.map_sum]
      apply Finset.dvd_sum
      intro z hz
      rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff
        (map_ne_zero (n _ (Finset.mem_filter.mp hz).1))).mp (Finset.mem_filter.mp hz).2) _
    omega
  let A := ((p.map ι).roots.toFinset).biUnion V
  have cap : A.card≤ p.natDegree*i := by
    apply Finset.card_biUnion_le.trans
    have b := Finset.sum_le_card_nsmul ((p.map ι).roots.toFinset) (fun x=>(V x).card) i (fun x _ => bd x)
    exact b.trans (Nat.mul_le_mul_right _ (roots47_count p))
  have eq (w : K) (hw : w∈T\A) (x : F) (hx : x∈(p.map ι).roots.toFinset) : d x w=d x (h x) := by
    obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hw
    exact le_antisymm (le_of_not_gt (fun t => hn (Finset.mem_biUnion.mpr
      ⟨x,hx,Finset.mem_filter.mpr ⟨hw,t⟩⟩))) (hmin x w hw)
  exact ⟨T\A,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left cap _),fun z hz w hw x hx => (eq z hz x hx).trans (eq w hw x hx).symm⟩

theorem selectOrders47 (pa : Param47 S 84 f.a) (pb : Param47 S 84 (fun z=>f.H*f.b z))
    (bn : ∀z∈S,f.b z≠0) (qn : ∀z∈S,(f.a z*(f.H*f.b z)).derivative≠0)
    {U:Finset K} (sub:U⊆S) (hs : 9000000000≤ U.card)
    (i:K→+*F) (A:K[X]) (ad:A.natDegree≤5000000) :
    ∃W⊆U, 3000000000≤ W.card ∧ ∀z∈W,∀w∈W,∀x:F,0< v4 i x A →
      v4 i x (f.a z)=v4 i x (f.a w) ∧ v4 i x (f.b z)=v4 i x (f.b w) ∧
      v4 i x ((f.a z*(f.H*f.b z)).derivative)=v4 i x ((f.a w*(f.H*f.b w)).derivative) := by
  obtain ⟨V,vu,vc,va⟩ := pa.select_v4roots i sub (Finset.card_pos.mp (by omega))
      (fun z hz => f.an z (sub hz)) A
  have vs := vu.trans sub
  obtain ⟨T,tv,tc,tb⟩ := pb.select_v4roots i vs (Finset.card_pos.mp (by omega))
      (fun z hz => mul_ne_zero f.hn (bn z (vs hz))) A
  have ts := tv.trans vs
  obtain ⟨W,wt,wc,wq⟩ := (pa.mul pb).deriv.select_v4roots i ts (Finset.card_pos.mp (by omega))
      (fun z hz => qn z (ts hz)) A
  have wv := wt.trans tv
  have ws := wv.trans vs
  refine ⟨W,wv.trans vu,by omega,?_⟩
  intro z hz w hw x ax
  have xm : x∈(A.map i).roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    by_contra n
    change 0<(rootMultiplicity x (A.map i):ℤ) at ax
    rw [←count_roots,Multiset.count_eq_zero.mpr n] at ax
    omega
  have b : v4 i x (f.H*f.b z)=v4 i x (f.H*f.b w) :=
    congrArg (fun n : ℕ => (n:ℤ)) (tb z (wt hz) w (wt hw) x xm)
  rw [vmul i x f.hn (bn z (ws hz)),vmul i x f.hn (bn w (ws hw))] at b
  exact ⟨congrArg (fun n : ℕ => (n:ℤ)) (va z (wv hz) w (wv hw) x xm),add_left_cancel b,
      congrArg (fun n : ℕ => (n:ℤ)) (wq z hz w hw x xm)⟩

end
end Span47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] (i : K →+* F)

theorem vmax47 (x : F) (a:K[X]) (an:a≠0) : v4 i x a≤ a.natDegree := by
  have b := natDegree_le_of_dvd (pow_rootMultiplicity_dvd (a.map i) x) (mapN i an)
  rw [natDegree_pow,natDegree_X_sub_C,mul_one,natDegree_map] at b
  exact Int.ofNat_le.mpr b

theorem finite_common47 (W:Finset K) (sub:W⊆S) (hs:85≤ W.card)
    (pb : Param47 S 84 (fun z=>f.H*f.b z)) (bn : ∀z∈S,f.b z≠0)
    (T : K[X]) (tn:T≠0)
    (same : ∀z∈W,∀w∈W,∀x:F,0< v4 i x T → v4 i x (f.b z)=v4 i x (f.b w)) :
    ∃ B:K[X], B≠0 ∧ (∀z∈S,B∣f.b z) ∧
      ∀z∈W,∀x:F,0< v4 i x T → v4 i x (f.b z)≤ v4 i x B := by
  obtain ⟨y,hy⟩:=Finset.card_pos.mp (show 0< W.card by omega)
  let B:=EuclideanDomain.gcd (f.b y) (T^315780)
  have byn:=bn y (sub hy)
  have n : B≠0 := fun h=> byn (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  have dv : B∣f.b y := EuclideanDomain.gcd_dvd_left _ _
  have dc : ∀z∈W,B∣f.b z := by
    intro z hz
    apply at4_dvd47 i n
    intro x _
    by_cases h : 0< v4 i x T
    · rw [same z hz y hy x h]
      exact vdvd i x byn dv
    have d : B∣T^315780 := EuclideanDomain.gcd_dvd_right _ _
    have a := vdvd i x (pow_ne_zero _ tn) d
    rw [vpow i x tn] at a
    have := vnn i x (f.b z)
    omega
  refine ⟨B,n,?_,?_⟩
  · intro z hz
    apply (mul_dvd_mul_iff_left f.hn).mp
    have e := pb.interpolate sub (by omega) z hz
    rw [e]
    exact Finset.dvd_sum fun u hu => dvd_mul_of_dvd_right (mul_dvd_mul_left _ (dc u hu)) _
  intro z hz x h
  rw [same z hz y hy x h]
  have bd := (vmax47 i x _ byn).trans (Int.ofNat_le.mpr (f.bd y (sub hy)))
  have g : At4 i x B (v4 i x (f.b y)) := by
    rw [show B=_ from EuclideanDomain.gcd_eq_gcd_ab (f.b y) (T^315780)]
    exact (((a4 i x _).mul (a40 i x _)).weaken (by omega)).add
      ((((a4 i x T).pow 315780).mul (a40 i x _)).weaken (by omega))
  exact g n

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

private theorem ab_det49 {d : K[X]} (A : Matrix (Fin 4) (Fin 4) K[X])
    (an : A.det≠0) (rows : ∀ i, ∃z∈S,A i=f.row z)
    (div:s.D*d∣A.det) (data : ∀z∈S,AbRow g p z) (κ : ℕ)
    (st : ∀z,∀h:z∈S,cost (data z h).D+r.l.natDegree=κ) :
    (s.D*d).natDegree+2*r.l.natDegree≤4*κ ∧
    (∀ i,(d*s.U i).natDegree≤(2097148+4*κ)-2*r.l.natDegree) ∧
    (∀ i,(d*s.V i).natDegree+2*r.l.natDegree≤(4194300+4*κ)) := by
  choose z hz e using rows
  have kin:=st _ (hz 0)
  have kl:r.l.natDegree≤κ := by omega
  let L:=r.l.natDegree
  have ll : L≤20790 := (data _ (hz 0)).acaps.2.1
  let B : Fin 4 → K[X] := fun i => f.c (z i)
  let W : Fin 4 → ℕ := ![κ-L,κ-L,κ,κ]
  have hn := congrArg natDegree r.hl
  rw [natDegree_mul f.hn AbRow.low,locator_degree] at hn
  have n : f.H.natDegree+L=2097152 := hn
  have bands (i:Fin 4) : (f.a (z i)).natDegree+L≤κ ∧
      (f.b (z i)).natDegree≤κ ∧ (B i).natDegree+L≤(4194300+κ) := by
    let y:=data (z i) (hz i)
    have pr : cost y.D+r.l.natDegree=κ := st _ (hz i)
    have sh := y.w.cap.short
    rw [←y.lh] at sh
    have v := (y.w.guard47 y.unpaid).2.2.2.2.1
    have bg := congrArg natDegree y.b
    rw [natDegree_mul f.hn y.b_ne] at bg
    obtain ⟨ta,tb,tc⟩:=degABC y.D
    norm_num [wY] at ta tb tc
    unfold B L
    rw [y.a,y.q0]
    omega
  have bounds (i j:Fin 4) : (A i j).natDegree≤ W j := by
    rw [e]
    have aux (n : ℕ) {p : K[X]} : (C ((z i)^q)^n*p).natDegree≤ p.natDegree := by
      apply natDegree_mul_le.trans
      rw [←map_pow,natDegree_C,zero_add]
    obtain ⟨a,b,_⟩:=bands i
    have ad : (f.a (z i)).natDegree≤κ-L := by omega
    fin_cases j
    · exact ad
    · exact (aux 4).trans ad
    · exact b
    · exact (aux 2).trans b
  have cr (j:Fin 4) : (A.cramer B j).natDegree+(if j.val<2 then 2 else 3)*L≤(4194300+4*κ) := by
    rw [Matrix.cramer_apply]
    have q0 := det_degree (A.updateCol j B) (fun u=>if u=j then (4194300+κ)-L else W u) (by
      intro i l
      by_cases h : l=j
      · subst l
        rw [ite_eq_left rfl,Matrix.updateCol_self]
        have := (bands i).2.2
        omega
      rw [ite_eq_right h,Matrix.updateCol_ne h]
      exact bounds i l)
    rw [Fin.sum_univ_four] at q0
    fin_cases j <;> norm_num [W] at q0 ⊢ <;> omega
  have m (i : Fin 4) : A i ⬝ᵥ s.mainV=s.D*B i := by rw [e];exact s.main_eq _ (hz i)
  have c := det_degree A W bounds
  rw [Fin.sum_univ_four] at c
  have dv := (natDegree_le_of_dvd div an).trans c
  have d0 : (s.D*d).natDegree+2*L≤4*κ := by norm_num [W] at dv;omega
  obtain ⟨u,ue⟩ := div
  have un : u≠0 := by intro h;rw [ue,h,mul_zero] at an;exact an rfl
  have deg (j : Fin 4) : (d*s.mainV j).natDegree+(if j.val<2 then 2 else 3)*L≤(4194300+4*κ) := by
    have g := cramer_value A B s.mainV s.D m j
    rw [ue,mul_assoc s.D,mul_assoc s.D] at g
    have g := mul_left_cancel₀ s.dn g
    have dg := cr j
    rw [←g,show d*u*s.mainV j=u*(d*s.mainV j) by ring] at dg
    by_cases h : d*s.mainV j=0
    · rw [h,natDegree_zero];split <;> omega
    rw [natDegree_mul un h] at dg
    omega
  have low (p : K[X]) (h : (d*(f.H*p)).natDegree+3*L≤(4194300+4*κ)) :
       (d*p).natDegree≤(2097148+4*κ)-2*L := by
    by_cases nn : d*p=0
    · simp [nn]
    rw [mul_left_comm,natDegree_mul f.hn nn] at h
    omega
  refine ⟨d0,?_,?_⟩
  · intro i;fin_cases i
    · exact low _ (deg 2)
    · exact low _ (deg 3)
  · intro i;fin_cases i
    · exact deg 0
    · exact deg 1

include g in
theorem trimCaps47 (data:∀z∈S,AbRow g p z) (κ:ℕ) (st:∀z,∀h:z∈S,cost (data z h).D+r.l.natDegree=κ) (U:Finset K) (sub:U⊆S) (hs : 9000000000≤ U.card)
    (det : g.DetCovered U) (nf : ¬(f.restrict sub).Dependent)
    (B : K[X]) (bn : B≠0) (bd : ∀z∈S,B∣f.b z) :
    2*(g.t.natDegree+r.l.natDegree)+B.natDegree≤4*κ ∧ B.natDegree≤207840 ∧
    (∀ i,(B*s.V i).natDegree+2*r.l.natDegree≤(4194300+4*κ)) ∧
    ∀z:K,2*(g.nz z).natDegree+B.natDegree+2*r.l.natDegree≤(2097148+4*κ) := by
  obtain ⟨A,an,row⟩:=(f.restrict sub).select_rows nf
  have full : ∀i,∃z∈U,A i=f.row z := by
    intro i;obtain ⟨z,h,e⟩:=row i;exact ⟨z,h,e⟩
  have d := det A full B 1 (fun z hz=>bd z (sub hz)) (fun _ _=>one_dvd _) isCoprime_one_right
  rw [one_pow,mul_one,←g.dn] at d
  obtain ⟨dv,du,db⟩:=ab_det49 g p _ an (fun j=>by
    obtain ⟨z,h,e⟩:=full j;exact ⟨z,sub h,e⟩) d data κ st
  have t:=dv
  rw [g.dn,natDegree_mul (pow_ne_zero _ g.tn) bn,natDegree_pow] at t
  have ll := r.ld
  obtain ⟨z0,hz0⟩:=Finset.card_pos.mp (show 0< U.card by omega)
  have kp := st z0 (sub hz0)
  refine ⟨by omega,?_,db,?_⟩
  · have ne : ∃i,s.W i≠0 := by
      by_contra! h
      obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0< U.card by omega)
      exact wz_ne47 (g:=g) z (sub hz) (by simp [wz,part,h])
    obtain ⟨i,hi⟩:=ne
    have e : B^2*f.H^3*s.W i=(B*s.U i)^2+s.D*B*(B*s.V i) := by
      linear_combination B^2*s.W_eq i
    have ub := du i
    have a:=natDegree_add_le ((B*s.U i)^2) (s.D*B*(B*s.V i))
    rw [←e,natDegree_mul (mul_ne_zero (pow_ne_zero _ bn) (pow_ne_zero _ f.hn)) hi,
      natDegree_mul (pow_ne_zero _ bn) (pow_ne_zero _ f.hn),natDegree_pow,natDegree_pow,natDegree_pow] at a
    have b:=natDegree_mul_le (p:=s.D*B) (q:=B*s.V i)
    have v:=db i
    have hn:=congrArg natDegree r.hl
    rw [natDegree_mul f.hn AbRow.low,locator_degree] at hn
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0< U.card by omega)
    have wt:=(data z (sub hz)).w.weight50
    have ki:=st z (sub hz)
    rw [←(data z (sub hz)).lh] at wt
    omega
  · intro z
    have d : B*(g.nz z)^2=part (fun i=>B*s.U i) (C (z^q)^2) := by rw [←g.nz_sq,part,part];ring
    have u:=part_deg du (z^q) 2
    by_cases h:g.nz z=0
    · rw [h,natDegree_zero];omega
    rw [←d,natDegree_mul bn (pow_ne_zero _ h),natDegree_pow] at u;omega

namespace Parts
variable (B : K[X]) (κ:ℕ) (bn0 : B≠0) (db : ∀ i,(B*s.V i).natDegree+2*r.l.natDegree≤(4194300+4*κ))
include g bn0 db
theorem adegree48 (i : Fin 2) (an : p.A i≠0) :
    2*2097152+4*(p.A i).natDegree+B.natDegree ≤ 2*(g.t.natDegree+r.l.natDegree) + (4194300+4*κ) := by
  have E := g.wp r i
  rw [p.eq,show Ndom^3*(p.A i^4+Ndom*p.B i^4)=
      (Ndom^2*Ndom)*p.A i^4+(Ndom*p.B i)^4 by ring] at E
  have e := congrArg derivative E
  rw [derivative_add,derivative_fourth,add_zero,derivative_mul,derivative_fourth,mul_zero,
    add_zero,derivative_mul,derivative_square,zero_mul,zero_add,derivative_add,
    derivative_fourth,zero_add,locator_structure.1] at e
  have n := C_ne_zero.mpr locator_structure.2.1
  have d := congrArg natDegree e
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ ndomN) n) (pow_ne_zero _ an),
    natDegree_mul (pow_ne_zero _ ndomN) n,natDegree_pow,natDegree_pow,
    natDegree_C,locator_degree] at d
  have h := natDegree_derivative_le (g.t^2*r.l^4*s.V i)
  have a := natDegree_mul_le (p:=g.t^2*r.l^4) (q:=s.V i)
  have b := natDegree_mul_le (p:=g.t^2) (q:=r.l^4)
  rw [natDegree_pow,natDegree_pow] at b
  have c := r.ld
  have v := db i
  have vn : s.V i≠0 := by
    intro vv
    rw [vv,mul_zero,map_zero,natDegree_zero] at d
    omega
  rw [natDegree_mul bn0 vn] at v
  omega
theorem bdegree48 (i : Fin 2) (bn : p.B i≠0) :
    4*(p.B i).natDegree + 2097156+B.natDegree ≤ 2*(g.t.natDegree+r.l.natDegree)+4*κ := by
  have wd := natDegree_mul_le.trans (Nat.add_le_add r.ld (s.W_deg i))
  have h := ab_small _ _ _ (p.eq i) wd bn
  have e := p.adegree48 g B κ bn0 db i h.1
  omega

theorem bz48 {z:K} (y:AbRow g p z) :
    4*(p.BB z).natDegree+2097156+B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*κ := by
  have emin : 2097156+B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*κ := by
    by_contra! h
    have e (i:Fin 2) : p.B i=0 := by
      by_contra n
      have := p.bdegree48 g B κ bn0 db i n
      omega
    apply y.bb
    simp [BB,part,e]
  have bd (i:Fin 2) : 4*(p.B i).natDegree+2097156+B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*κ := by
    by_cases v:p.B i=0
    · rw [v,natDegree_zero];exact emin
    · exact p.bdegree48 g B κ bn0 db i v
  have b := natDegree_add_le (p.B 0) (C (z^q)*p.B 1)
  have t := natDegree_mul_le (p:=C (z^q)) (q:=p.B 1)
  rw [natDegree_C] at t
  have b0:=bd 0
  have b1:=bd 1
  unfold BB part
  omega
end Parts

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] (i : K →+* F)

structure Batch (g:s.Square) (p:Parts (s:=s) r) (i:K→+*F) where
  W : Finset K
  card : 2000000000≤ W.card
  row : ∀z∈W, AbRow g p z
  k : Root4
  y : K
  hy : y∈S
  T : K[X]
  sp : T=Ndom*g.t*p.FF y
  sameA : ∀z∈W,∀w∈W,∀x:F,0< v4 i x T → v4 i x (f.a z)=v4 i x (f.a w)
  same : ∀z∈W,∀w∈W,∀x:F,0< v4 i x T →
    v4 i x (f.b z)=v4 i x (f.b w) ∧
    v4 i x (f.a z*(f.H*f.b z)).derivative=v4 i x (f.a w*(f.H*f.b w)).derivative
  B : K[X]
  bn : B≠0
  bv : ∀z∈W,∀x:F,0< v4 i x T → v4 i x (f.b z)≤ v4 i x B
  κ : ℕ
  sameκ : ∀z,∀h:z∈W,cost (row z h).D+r.l.natDegree=κ
  cap : 2*(g.t.natDegree+r.l.natDegree)+B.natDegree≤4*κ
  bc : B.natDegree≤207840
  vd : ∀ i,(B*s.V i).natDegree+2*r.l.natDegree≤4194300+4*κ
  ud : ∀z:K,2*(g.nz z).natDegree+B.natDegree+2*r.l.natDegree≤2097148+4*κ

include g p in
theorem batch47 (U:Finset K) (sub:U⊆S) (hs : 9000000000≤ U.card)
    (det : g.DetCovered U) (nf : ¬(f.restrict sub).Dependent)
    (pa : Param47 S 84 f.a) (pb : Param47 S 84 (fun z=>f.H*f.b z))
    (data : ∀z∈S,AbRow g p z) (κ:ℕ)
    (st:∀z,∀h:z∈S,cost (data z h).D+r.l.natDegree=κ) : Nonempty (Batch g p i) := by
  obtain ⟨y,sy⟩:=Finset.card_pos.mp (show 0< U.card by omega)
  have hy:=sub sy
  let T:=Ndom*g.t*p.FF y
  have tn : T≠0 := mul_ne_zero (mul_ne_zero ndomN g.tn) (p.fn g _ hy)
  have td : T.natDegree≤5000000 := by
    have d := natDegree_mul_le (p:=Ndom) (q:=g.t)
    rw [locator_degree] at d
    have q:=p.fdz g (data y hy)
    have t:=g.td
    exact natDegree_mul_le.trans (by omega)
  have bn (z:K) (h:z∈S) := (data z h).b_ne
  have qn (z:K) (h:z∈S) : (f.a z*(f.H*f.b z)).derivative≠0 := by
    rw [←(data z h).qeq];exact pow_ne_zero _ (data z h).qn
  obtain ⟨W,sw,c,e⟩:=selectOrders47 pa pb bn qn sub hs i T td
  have ws:=sw.trans sub
  obtain ⟨B,n,d,v⟩:=finite_common47 i W ws (by omega) pb bn T tn
    (fun z hz w hw x xx => (e z hz w hw x xx).2.1)
  obtain ⟨cap,bc,vd,ud⟩:=g.trimCaps47 p data κ st U sub hs det nf B n d
  obtain ⟨k⟩:=root4
  refine ⟨⟨W,by omega,fun z hz=>data z (ws hz),k,y,hy,T,rfl,?_,?_,B,n,v,κ,fun z hz=>st z (ws hz),cap,bc,vd,ud⟩⟩
  · exact fun z hz w hw x xx => (e z hz w hw x xx).1
  exact fun z hz w hw x xx => (e z hz w hw x xx).2

namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i : K →+* F}
variable {g : s.Square} {p : Parts (s:=s) r} (b : Batch g p i)

def u (z:K) := if h:z∈b.W then (b.row z h).u b.k else 0
def β (z:K) := if h:z∈b.W then (b.row z h).β else 0
def m (z:K) := if h:z∈b.W then (b.row z h).m else 0
def A (z:K) := if h:z∈b.W then (b.row z h).A else 0

theorem sub : b.W⊆S := fun _ h => (b.row _ h).hz
theorem ue {z:K} (h:z∈b.W) : b.u z=(b.row z h).u b.k := dif_pos h
theorem βe {z:K} (h:z∈b.W) : b.β z=(b.row z h).β := dif_pos h
theorem me {z:K} (h:z∈b.W) : b.m z=(b.row z h).m := dif_pos h
theorem ae {z:K} (h:z∈b.W) : b.A z=(b.row z h).A := dif_pos h
theorem udg {z:K} (h:z∈b.W) : (b.u z).natDegree≤85450 := by
  rw [b.ue h];exact ((b.row z h).bcaps b.k).1
theorem βdg {z:K} (h:z∈b.W) : (b.β z).natDegree≤85450 := by
  rw [b.βe h];exact ((b.row z h).bcaps b.k).2.1
theorem mdg {z:K} (h:z∈b.W) : (b.m z).natDegree≤170898 := by
  rw [b.me h];exact (b.row z h).mcaps.1
theorem βn {z:K} (h:z∈b.W) : b.β z≠0 := by rw [b.βe h];exact (b.row z h).bn
theorem mn {z:K} (h:z∈b.W) : b.m z≠0 := by rw [b.me h];exact (b.row z h).mn
theorem meas (z:K) (hz:z∈b.W) :
    Measure (g.t.natDegree+r.l.natDegree) b.B.natDegree (b.row z hz).J.natDegree
      (b.row z hz).Δ.natDegree (over47 (b.row z hz).σ) (b.β z).natDegree
      (b.row z hz).E.natDegree (p.BB z).natDegree b.κ r.l.natDegree (b.row z hz).D.n3 := by
  let v:=b.row z hz
  have d:=(v.joint b.k).1
  have l:=v.big b.k (b.ud z)
  have k:=p.bz48 g b.B b.κ b.bn b.vd v
  have a:=b.βdg hz
  rw [b.βe hz] at a
  rw [b.βe hz]
  have st:cost v.D+r.l.natDegree=b.κ := b.sameκ z hz
  have raw:=v.w.cap.raw
  have sh:=v.w.cap.short
  have sy:=v.w.cap.syz
  have high:=v.w.cap.high
  have wt:=v.w.weight50
  have ac:=v.acaps
  change Measure _ _ v.J.natDegree v.Δ.natDegree (over47 v.σ) v.β.natDegree v.E.natDegree _ _ _ v.D.n3
  rw [←v.lh] at sh wt sy raw
  rw [←v.dd2,natDegree_pow] at sy raw
  change (3:ℤ)*v.D.n3≤ v.E.natDegree at high
  constructor
  · omega
  · exact_mod_cast b.cap
  · exact_mod_cast b.bc
  · omega
  · exact_mod_cast a
  · exact_mod_cast k
  · exact_mod_cast l
  · omega
  · omega
  · unfold AbRow.E
    omega
end Batch

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i : K →+* F}
variable {g : s.Square} {p : Parts (s:=s) r} (b : Batch g p i)

section
theorem inside52 {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F)
    (ht:0< v4 i x b.T) :
    2*(v4 i x (b.row z hz).Δ+v4 i x (loc (Twin.triple49 (b.row z hz).D))) ≤ 4*v4 i x (b.A w)+v4 i x b.B := by
  let y:=b.row z hz
  have h0 := (b.row w hw).vqa i x
  rw [←b.ae hw] at h0
  have d := vdvd i x y.qn y.qd
  have rr := (b.same z hz w hw x ht).2
  rw [←y.qeq,vpow i x y.qn] at rr
  have u := vnn i x r.l
  have v := vnn i x (b.row w hw).E
  have e := b.bv w hw x ht
  change 2*(v4 i x y.Δ+v4 i x (loc (Twin.triple49 y.D)))≤_
  have q : v4 i x y.Δ+v4 i x (loc (Twin.triple49 y.D))≤v4 i x y.Q:=by
    by_cases h:0<v4 i x (loc (Twin.triple49 y.D))
    · rw [(Twin.vtriple49 i x h).2]
      exact y.w.triple_q52 i x h
    omega
  omega

theorem inside {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F)
    (ht:0< v4 i x b.T) :
    2*v4 i x (b.row z hz).Δ ≤ 4*v4 i x (b.A w)+v4 i x b.B := by
  have := b.inside52 hz hw x ht
  have := vnn i x (loc (Twin.triple49 (b.row z hz).D))
  omega

theorem outside {z:K} (hz:z∈b.W) (x:F) (ht:v4 i x b.T=0) :
    4*v4 i x (b.row z hz).Δ+2*v4 i x (b.row z hz).J≤8*v4 i x (p.BB z)+5*v4 i x (b.row z hz).E := by
  have n:=p.fn g _ b.hy
  have m:=p.fn g _ (b.sub hz)
  have f0:=vnn i x (p.FF b.y)
  have t:=vnn i x g.t
  have u:=vnn i x Ndom
  rw [b.sp,vmul i x (mul_ne_zero ndomN g.tn) n,vmul i x ndomN g.tn] at ht
  have d:=(b.row z hz).moving i x (by omega) (by omega) m
  have dv : p.FF z∣p.FF b.y*p.BB z := ⟨_,(p.pair g _ _).symm⟩
  have e:=vdvd i x (mul_ne_zero n (b.row z hz).bb) dv
  rw [vmul i x n (b.row z hz).bb] at e
  omega

theorem triple_score50 {z:K} (hz:z∈b.W) (x:F) :
    let T:=v4 i x (loc (Twin.triple49 (b.row z hz).D))
    T≤ v4 i x Ndom ∧ 3*T≤ v4 i x (b.row z hz).E := by
  let y:=b.row z hz
  change v4 i x (loc (Twin.triple49 y.D))≤_ ∧ 3*v4 i x (loc (Twin.triple49 y.D))≤ v4 i x y.w.E
  by_cases h : 0< v4 i x (loc (Twin.triple49 y.D))
  · have := Twin.vtriple49 i x h
    have := y.w.price_triple49 i x y.c h
    have := vnn i x (loc (off y.σ))
    omega
  have := vnn i x Ndom
  have := vnn i x y.w.E
  omega

theorem triple_b52 {z:K} (hz:z∈b.W) (x:F) (h:0<v4 i x b.T)
    (trp:0<v4 i x (loc (Twin.triple49 (b.row z hz).D))) :
    2≤v4 i x b.B ∧ (v4 i x (b.row z hz).E=3 → 3≤v4 i x (f.b z)):=by
  let y:=b.row z hz
  have gj:=(y.w.v_bound49 i x trp).2.1
  rw [←y.b,vmul i x f.hn y.b_ne] at gj
  have l:=Twin.low_zero52 i x trp
  rw [←y.lh] at l
  have hl:=congrArg (v4 i x) r.hl
  rw [vmul i x f.hn (AbRow.low (r:=r))] at hl
  have:=Twin.vtriple49 i x trp
  have:=b.bv z hz x h
  refine ⟨by omega,?_⟩
  intro em
  have m:=((y.w.price_triple49 i x y.c trp).2 em).2
  have := y.vmn i x
  have := y.vmb i x
  change v4 i x y.E=3 at em
  omega

theorem triple_first52 {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F)
    (ht:0<v4 i x (loc (Twin.triple49 (b.row z hz).D))) (em:v4 i x (b.row z hz).E≤4) :
    1≤v4 i x (b.A w):=by
  let y:=b.row z hz
  have t:0<v4 i x b.T:=by
    rw [b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn]
    have:=Twin.vtriple49 i x ht
    have:=vnn i x (p.FF b.y)
    have:=vnn i x g.t
    omega
  have av:=(y.w.v_bound49 i x ht).1
  have eq:y.β^4=(y.D.gj 2*y.E).derivative:=by
    rw [AbRow.E,AbRow.β,←y.w.js,y.c.jj,←pow_mul]
  have vb:=((a4 i x (y.D.gj 2)).mul (a4 i x y.E)).deriv
  rw [←eq] at vb
  have v:=vb (pow_ne_zero 4 y.bn)
  rw [vpow i x y.bn] at v
  have va:=vtri i x (pow_ne_zero 4 y.an)
    (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.g2_ne_zero) y.w.en)
    (mul_ne_zero ndomN (pow_ne_zero _ y.bn)) y.c.a4
  rw [vpow i x y.an,vmul i x (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.g2_ne_zero) y.w.en,
      vmul i x (C_ne_zero.mpr y.w.mn) y.D.g2_ne_zero,vconst,vmul i x ndomN (pow_ne_zero _ y.bn),
      vpow i x y.bn] at va
  have h0:=y.vqa i x
  have h1:=(b.row w hw).vqa i x
  rw [←b.ae hw] at h1
  obtain ⟨sameB,sameQ⟩:=b.same z hz w hw x t
  have:=vnn i x (b.row w hw).E
  have := Twin.vtriple49 i x ht
  change v4 i x y.E≤4 at em
  norm_num only [Nat.cast_ofNat] at v va
  unfold AbRow.E at h0 em v
  omega

theorem triple_row51 {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F)
    (ht:0<v4 i x (loc (Twin.triple49 (b.row z hz).D))) (em:v4 i x (b.row z hz).E=3) :
    3≤v4 i x (b.row w hw).E ∧ 1≤v4 i x (b.A w) ∧ 1≤v4 i x (b.β w) := by
  have t:0<v4 i x b.T:=by
    rw [b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn]
    have:=Twin.vtriple49 i x ht
    have:=vnn i x (p.FF b.y)
    have:=vnn i x g.t
    omega
  have pw:3≤v4 i x (b.row w hw).E:=by
    have h0:=(b.row z hz).vqa i x
    have h1:=(b.row w hw).vqa i x
    obtain ⟨sameB,sameQ⟩:=b.same z hz w hw x t
    have:=vnn i x (b.row w hw).E
    omega
  refine ⟨pw,?_⟩
  let y:=b.row w hw
  rw [b.ae hw,b.βe hw]
  change 1≤v4 i x y.A ∧ 1≤v4 i x y.β
  have pd:=((a40 i x (f.a w)).mul (a4 i x y.E)).deriv
  have bd:y.β^4=(f.a w*y.E).derivative:=by
    rw [y.a,AbRow.E,AbRow.β,←y.w.js,y.c.jj,←pow_mul]
  rw [←bd] at pd
  have vb:=pd (pow_ne_zero 4 y.bn)
  rw [vpow i x y.bn] at vb
  have va:=vtri i x (pow_ne_zero 4 y.an)
    (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.g2_ne_zero) y.w.en)
    (mul_ne_zero ndomN (pow_ne_zero _ y.bn)) y.c.a4
  rw [vpow i x y.an,vmul i x (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.g2_ne_zero) y.w.en,
      vmul i x (C_ne_zero.mpr y.w.mn) y.D.g2_ne_zero,vconst,vmul i x ndomN (pow_ne_zero _ y.bn),vpow i x y.bn] at va
  have:=vnn i x (y.D.gj 2)
  have:=vnn i x Ndom
  change 3≤v4 i x y.w.E at pw
  change 0+v4 i x y.w.E-1≤_ at vb
  norm_num at va vb
  omega

theorem bill {z:K} (hz:z∈b.W) {L Q:K[X]} (ln:L≠0)
    (qn:Q≠0) (fd:g.t∣L*p.FF z) (dd:g.t∣L*p.dd g z)
    (deep:∀x:F,0<v4 i x (loc (Twin.triple49 (b.row z hz).D)) → v4 i x (b.row z hz).E≤4 →
      (v4 i x (b.row z hz).E=3 → 4≤v4 i x L) ∧ ∃L' : K[X],L'≠0 ∧ v4 i x L'+1≤v4 i x L ∧ g.t∣L'*p.FF z ∧ g.t∣L'*p.dd g z)
    (fixed:∀x:F,0< v4 i x b.T → 4*(v4 i x (b.row z hz).Δ+v4 i x (loc (Twin.triple49 (b.row z hz).D)))+
       2*v4 i x b.B≤v4 i x Q)
    (high:∀x:F,0< v4 i x b.T →
       4*v4 i x L+v4 i x (f.b z)+3*v4 i x r.l+3*v4 i x b.B≤ v4 i x Q) :
    2*(b.row z hz).J.natDegree+4*(b.row z hz).Δ.natDegree+20*(b.row z hz).D.n3≤
       Q.natDegree+5*(b.row z hz).E.natDegree+8*(p.BB z).natDegree := by
  let y:=b.row z hz
  have tr:=loc_nonzero (Twin.triple49 y.D)
  have dv : y.J^2*y.Δ^4*loc (Twin.triple49 y.D)^20 ∣ Q*y.E^5*p.BB z^8 := by
    apply at4_dvd47 i (mul_ne_zero (mul_ne_zero (pow_ne_zero _ y.jn) (pow_ne_zero _ y.dn)) (pow_ne_zero _ tr))
    intro x _
    have vtr : v4 i x (loc (Twin.triple49 y.D))≤ v4 i x Ndom ∧ 3*v4 i x (loc (Twin.triple49 y.D))≤ v4 i x y.E := b.triple_score50 hz x
    rw [vmul i x (mul_ne_zero (pow_ne_zero _ y.jn) (pow_ne_zero _ y.dn)) (pow_ne_zero _ tr),vpow i x tr,vmul i x (pow_ne_zero _ y.jn) (pow_ne_zero _ y.dn),
       vmul i x (mul_ne_zero qn (pow_ne_zero _ y.en)) (pow_ne_zero _ y.bb),
       vmul i x qn (pow_ne_zero _ y.en),vpow i x y.jn,vpow i x y.dn,vpow i x y.en,vpow i x y.bb]
    norm_num only [Nat.cast_ofNat]
    have e:=vnn i x y.E
    have w:=vnn i x (p.BB z)
    have q:=vnn i x Q
    have t:=vnn i x b.T
    have n:=vnode i x
    have j:=y.j_even i x
    have bn:=vnn i x b.B
    by_cases h:0< v4 i x b.T
    · have fix:=fixed x h
      have hi:=high x h
      have bb:=vnn i x (f.b z)
      have l:=vnn i x r.l
      change 4*(v4 i x y.Δ+v4 i x (loc (Twin.triple49 y.D)))+2*v4 i x b.B≤_ at fix
      by_cases trp:0<v4 i x (loc (Twin.triple49 y.D))
      · have bm:=b.triple_b52 hz x h trp
        change 2≤v4 i x b.B ∧ (v4 i x y.E=3 → 3≤v4 i x (f.b z)) at bm
        have := b.bv z hz x h
        by_cases special : v4 i x y.E≤4
        · obtain ⟨hv,L',ln',down,fd',dd'⟩:=deep x trp special
          by_cases s:v4 i x Ndom+v4 i x y.E< v4 i x y.J
          · have u:=y.high i x s ln' fd' dd'
            omega
          by_cases em:v4 i x y.E=3
          · have dt:=hv em
            have ds:=((y.w.price_triple49 i x y.c trp).2 em).1
            rw [←y.dd2,vpow i x y.dn] at ds
            norm_num at ds
            omega
          omega
        by_cases s:v4 i x Ndom+v4 i x y.E< v4 i x y.J
        · have u:=y.high i x s ln fd dd
          omega
        omega
      by_cases s:v4 i x Ndom+v4 i x y.E< v4 i x y.J
      · have u:=y.high i x s ln fd dd
        omega
      omega
    · have h0 : v4 i x b.T=0 := by omega
      have u:=b.outside hz x h0
      change 4*v4 i x y.Δ+2*v4 i x y.J≤_+5*v4 i x y.E at u
      rw [b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn] at h0
      have g0:=vnn i x (p.FF b.y)
      have g1:=vnn i x g.t
      omega
  have d:=natDegree_le_of_dvd dv (mul_ne_zero (mul_ne_zero qn (pow_ne_zero _ y.en)) (pow_ne_zero _ y.bb))
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ y.jn) (pow_ne_zero _ y.dn)) (pow_ne_zero _ tr),
      natDegree_pow,Twin.triple_degree49,natDegree_mul (pow_ne_zero _ y.jn) (pow_ne_zero _ y.dn),
      natDegree_mul (mul_ne_zero qn (pow_ne_zero _ y.en)) (pow_ne_zero _ y.bb),
      natDegree_mul qn (pow_ne_zero _ y.en),natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow] at d
  exact d
end
section
theorem lose1 {z:K} (hz:z∈b.W) (D0:K[X]) (dn:D0≠0)
    (dd:D0.natDegree≤2*85450+2*(b.β z).natDegree)
    (fd:g.t∣D0*p.FF z) (gd:g.t∣D0*p.dd g z)
    (deep:∀x:F,0<v4 i x (loc (Twin.triple49 (b.row z hz).D)) → v4 i x (b.row z hz).E≤4 →
      (v4 i x (b.row z hz).E=3 → 4≤v4 i x D0) ∧ ∃L' : K[X],L'≠0 ∧ v4 i x L'+1≤v4 i x D0 ∧ g.t∣L'*p.FF z ∧ g.t∣L'*p.dd g z)
    (ab:∀x:F,0< v4 i x b.T → 4*(v4 i x (b.row z hz).Δ+v4 i x (loc (Twin.triple49 (b.row z hz).D)))≤4*v4 i x D0+2*v4 i x b.B) : False := by
  let Q:=D0^4*b.B^4*r.l^3
  have n:=AbRow.low (r:=r)
  have vn:=mul_ne_zero (pow_ne_zero 4 dn) (pow_ne_zero 4 b.bn)
  have qn:=mul_ne_zero vn (pow_ne_zero 3 n)
  have vp (x:F) : v4 i x Q=4*v4 i x D0+4*v4 i x b.B+3*v4 i x r.l := by
    unfold Q
    rw [vmul i x vn (pow_ne_zero _ n),vmul i x (pow_ne_zero _ dn) (pow_ne_zero _ b.bn),
       vpow i x dn,vpow i x b.bn,vpow i x n]
    norm_num
  have a:=b.bill hz dn (show Q≠0 from qn) fd gd deep
    (fun x xx=>by rw [vp];have:=ab x xx;have l:=vnn i x r.l;omega)
    (fun x xx=>by rw [vp];have:=b.bv z hz x xx;have l:=vnn i x b.B;omega)
  unfold Q at a
  rw [natDegree_mul vn (pow_ne_zero _ n),natDegree_mul (pow_ne_zero _ dn) (pow_ne_zero _ b.bn),
       natDegree_pow,natDegree_pow,natDegree_pow] at a
  norm_num at a
  have cap:=(b.row z hz).acaps
  have pay:=measure_stage1 (b.meas z hz)
  omega

end
end Batch
end Square
end Span47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)
namespace Mob47
section
def point (q:ℕ) (u β:K→ K[X]) (z:K) : Fin 4 → K[X] :=
  ![u z,C (z^q)*u z,β z,C (z^q)*β z]

theorem unit_diff (hq:q=1∨q=2) {y z:K} (ne:y≠z) : IsUnit (C (y^q)-C (z^q)) := by
  have sq : (C (y^q)-C (z^q))^2=zc47 q y-zc47 q z := by
    rw [sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2,sub_eq_add_neg,CharTwo.neg_eq]
    rfl
  have h := zc47_unit hq ne
  rw [←sq,pow_two] at h
  exact isUnit_of_mul_isUnit_left h

private theorem update_eq (A : Matrix (Fin 4) (Fin 4) K[X]) (i : Fin 4) (r : Fin 4 → K[X]) :
    (A.updateRow i r).det = (A.transpose.adjugate i) ⬝ᵥ r := by
  rw [←cramer_transpose_apply,cramer_eq_adjugate_mulVec]
  rfl

theorem adj_bound (A : Matrix (Fin 4) (Fin 4) K[X]) (i j : Fin 4)
    (ad : ∀ l k,(A l k).natDegree≤85450) :
    (A.transpose.adjugate i j).natDegree≤341800 := by
  let row : Fin 4 → K[X] := fun k => if j=k then 1 else 0
  have u := update_eq A i row
  have w : A.transpose.adjugate i ⬝ᵥ row=A.transpose.adjugate i j := by
    simp [dotProduct,row]
  rw [w] at u
  rw [←u]
  apply (det_degree _ (fun _=>85450) ?_).trans (by decide)
  intro k l
  by_cases e:k=i
  · subst k
    rw [Matrix.updateRow_self]
    unfold row
    split <;> simp
  rw [Matrix.updateRow_ne e]
  exact ad _ _

def Kernel (q:ℕ) (S:Finset K) (u β:K→ K[X]) : Prop :=
  ∃a b c d:K[X], (a≠0∨b≠0∨c≠0∨d≠0) ∧ (a*d+b*c).natDegree≤683600 ∧
    ∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b)

private theorem update {u β:K→ K[X]} (no : ¬Kernel q S u β)
    (A : Matrix (Fin 4) (Fin 4) K[X]) (an : A.det≠0) (i : Fin 4)
    (ad : ∀ l k,(A l k).natDegree≤85450) :
    ∃ z∈S, (A.updateRow i (point q u β z)).det≠0 := by
  let L := A.transpose.adjugate i
  have hn : L 2≠0∨L 3≠0∨L 0≠0∨L 1≠0 := by
    by_contra! h
    apply an
    have e := update_eq A i (A i)
    rw [Matrix.updateRow_eq_self] at e
    rw [e]
    change L ⬝ᵥ A i=0
    simp [dotProduct,Fin.sum_univ_four,h]
  by_contra! h
  apply no
  refine ⟨L 2,L 3,L 0,L 1,hn,?_,?_⟩
  · have d (k : Fin 4) : (L k).natDegree≤341800 := adj_bound A i k ad
    exact (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add (d 2) (d 1)))
      (natDegree_mul_le.trans (Nat.add_le_add (d 3) (d 0))))
  intro z hz
  have e := h z hz
  rw [update_eq] at e
  change L ⬝ᵥ point q u β z=0 at e
  simp [dotProduct,Fin.sum_univ_four,point,-map_pow] at e
  linear_combination e - β z*(L 2+C (z^q)*L 3)*CharTwo.two_eq_zero (R:=K[X])

theorem kernel47 {u β:K→ K[X]} (ud:∀z∈S,(u z).natDegree≤85450)
    (bd:∀z∈S,(β z).natDegree≤85450)
    (det:∀ w:Fin 4→ K,(∀i,w i∈S) → (Matrix.of fun i : Fin 4 => point q u β (w i)).det=0) :
    Kernel q S u β := by
  by_contra no
  have get (m : ℕ) (hm : m≤4) :
      ∃ (A : Matrix (Fin 4) (Fin 4) K[X]), A.det≠0 ∧
        (∀ l k,(A l k).natDegree≤85450) ∧ ∀ i : Fin 4, i.val< m → ∃ z∈S, A i=point q u β z := by
    induction m with
    | zero =>
      refine ⟨1,by rw [Matrix.det_one]; exact one_ne_zero,?_,fun i hi => by omega⟩
      intro i j
      rw [Matrix.one_apply]; split <;> simp
    | succ m ih =>
      obtain ⟨A,an,ad,old⟩ := ih (by omega)
      let j : Fin 4 := ⟨m,hm⟩
      obtain ⟨z,hz,n⟩ := update no A an j ad
      refine ⟨_,n,?_,?_⟩
      · intro i k
        by_cases e:i=j
        · subst i;rw [Matrix.updateRow_self]
          fin_cases k
          · exact ud z hz
          · exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact ud z hz)
          · exact bd z hz
          · exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact bd z hz)
        rw [Matrix.updateRow_ne e]
        exact ad _ _
      intro i hi
      by_cases h : i=j
      · subst i
        exact ⟨z,hz,Matrix.updateRow_self⟩
      · have lt : i.val< m := by
          have : i.val≠m := fun e => h (Fin.ext e)
          omega
        obtain ⟨y,hy,e⟩ := old i lt
        exact ⟨y,hy,(Matrix.updateRow_ne h).trans e⟩
  obtain ⟨A,n,_,e⟩ := get 4 le_rfl
  choose z hz ze using fun i : Fin 4 => e i i.isLt
  have eq : A=Matrix.of fun i : Fin 4 => point q u β (z i) := by
    ext i j : 2
    rw [ze i];rfl
  exact n (eq.symm ▸ det z hz)
end
section
def Good (q:ℕ) (S:Finset K) (u β:K→ K[X]) (k:ℕ) : Prop :=
  ∃a b c d:K[X], a*d+b*c≠0 ∧ (a*d+b*c).natDegree=k ∧
    ∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b)
def Primitive (a b c d:K[X]) : Prop :=
  ∀r:K[X],r∣a → r∣b → r∣c → r∣d → IsUnit r

theorem primitive {u β:K→ K[X]} {k:ℕ} (h:Good q S u β k) :
    ∃a b c d:K[X], a*d+b*c≠0 ∧ (a*d+b*c).natDegree≤ k ∧ Primitive a b c d ∧
       ∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b) := by
  have someP : ∃n,Good q S u β n := ⟨k,h⟩
  obtain ⟨a,b,c,d,ne,e,f⟩ := Nat.find_spec someP
  refine ⟨a,b,c,d,ne,e.le.trans (Nat.find_min' someP h),?_,f⟩
  intro r h1 h2 h3 h4
  obtain ⟨A,ha⟩ := h1
  obtain ⟨B,hb⟩ := h2
  obtain ⟨C0,hc⟩ := h3
  obtain ⟨D0,hd⟩ := h4
  have det : a*d+b*c=r^2*(A*D0+B*C0) := by rw [ha,hb,hc,hd];ring
  rw [det] at ne e
  have rn : r≠0 := by intro n; simp [n] at ne
  have good : Good q S u β (A*D0+B*C0).natDegree := by
    refine ⟨A,B,C0,D0,right_ne_zero_of_mul ne,rfl,?_⟩
    intro z hz
    have e0 := f z hz
    rw [ha,hb,hc,hd] at e0
    apply mul_left_cancel₀ rn
    linear_combination e0
  have cap := Nat.find_min' someP good
  rw [natDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),natDegree_pow] at e
  apply isUnit_iff_degree_eq_zero.mpr
  rw [degree_eq_natDegree rn,show r.natDegree=0 by omega]
  rfl

theorem two_points (a b g x y:K[X]) (ne:IsUnit (x-y))
    (p:g∣a+x*b) (r:g∣a+y*b) : g∣a ∧ g∣b := by
  have t : g∣(x-y)*b := by rw [show (x-y)*b=(a+x*b)-(a+y*b) by ring];exact dvd_sub p r
  have gb := ne.dvd_mul_left.mp t
  exact ⟨by simpa only [add_sub_cancel_right] using dvd_sub p (dvd_mul_of_dvd_right gb x),gb⟩

theorem generic (hq:q=1∨q=2) (S:Finset K) {a b c d:K[X]} (dn:a*d+b*c≠0)
    (pr:Primitive a b c d) :
    ∃V⊆S,S.card≤ V.card+(a*d+b*c).natDegree ∧
      ∀z∈V,IsCoprime (a+C (z^q)*b) (c+C (z^q)*d) := by
  let A (z:K) := a+C (z^q)*b
  let D (z:K) := c+C (z^q)*d
  let G (z:K) := EuclideanDomain.gcd (A z) (D z)
  let E := S.filter fun z => ¬IsCoprime (A z) (D z)
  have ga (z:K) : G z∣A z := EuclideanDomain.gcd_dvd_left _ _
  have gd (z:K) : G z∣D z := EuclideanDomain.gcd_dvd_right _ _
  have gdet (z:K) : G z∣a*d+b*c := by
    have f : a*d+b*c=A z*d+b*D z := by
      unfold A D
      linear_combination -C (z^q)*b*d*CharTwo.two_eq_zero (R:=K[X])
    rw [f]
    exact dvd_add (dvd_mul_of_dvd_left (ga _) _) (dvd_mul_of_dvd_right (gd _) _)
  have nz (z:K) : G z≠0 := ne_zero_of_dvd_ne_zero dn (gdet z)
  have cop (z w:K) (ne:z≠w) : IsCoprime (G z) (G w) := by
    let r := EuclideanDomain.gcd (G z) (G w)
    have rz : r∣G z := EuclideanDomain.gcd_dvd_left _ _
    have rw0 : r∣G w := EuclideanDomain.gcd_dvd_right _ _
    obtain ⟨ra,rb⟩ := two_points a b r _ _ (unit_diff hq ne) (rz.trans (ga _)) (rw0.trans (ga _))
    obtain ⟨rc,rd⟩ := two_points c d r _ _ (unit_diff hq ne) (rz.trans (gd _)) (rw0.trans (gd _))
    exact EuclideanDomain.gcd_isUnit_iff.mp (pr r ra rb rc rd)
  have pos (z:K) (hz:z∈E) : 1≤(G z).natDegree := by
    by_contra! h
    apply (Finset.mem_filter.mp hz).2
    apply EuclideanDomain.gcd_isUnit_iff.mp
    change IsUnit (G z)
    apply isUnit_iff_degree_eq_zero.mpr
    rw [degree_eq_natDegree (nz z),show (G z).natDegree=0 by omega]
    rfl
  have dvd : (∏ z∈E,G z) ∣ a*d+b*c := by
    apply Finset.prod_dvd_of_coprime _ (fun z _ => gdet z)
    exact fun z _ w _ h => cop z w h
  have cap := natDegree_le_of_dvd dvd dn
  rw [natDegree_prod _ _ (fun z _ => nz z)] at cap
  have size := (Finset.sum_le_sum pos).trans cap
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at size
  refine ⟨S\E,Finset.sdiff_subset,?_,?_⟩
  · exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) size)
  intro z hz
  obtain ⟨h,n⟩ := Finset.mem_sdiff.mp hz
  exact by_contra fun bad => n (Finset.mem_filter.mpr ⟨h,bad⟩)
end
end Mob47
end Span47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)
namespace Mob47
theorem project {u β:K→ K[X]} {a b c d:K[X]}
    (hq:q=1∨q=2) (hs:2000000000≤ S.card) (bn:∀z∈S,β z≠0)
    (n:a≠0∨b≠0∨c≠0∨d≠0) (zero:a*d+b*c=0)
    (eq:∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b)) :
    ∃V⊆S,1000000000≤ V.card ∧ ∃A D:K[X],IsCoprime A D ∧
        ∀z∈V,u z*D=β z*A := by
  let E := S.filter fun z=>c+C (z^q)*d=0
  have small : E.card≤1 := by
    refine Finset.card_le_one.mpr fun z hz w hw => ?_
    by_contra ne
    obtain ⟨xz,cz⟩ := Finset.mem_filter.mp hz
    obtain ⟨xw,cw⟩ := Finset.mem_filter.mp hw
    have ax (x:K) (hx:x∈S) (cx:c+C (x^q)*d=0) : a+C (x^q)*b=0 := by
      have ex := eq x hx
      rw [cx,mul_zero] at ex
      exact (mul_eq_zero.mp ex.symm).resolve_left (bn x hx)
    have cd := two_points c d 0 _ _ (unit_diff hq ne) (zero_dvd_iff.mpr cz) (zero_dvd_iff.mpr cw)
    have ab := two_points a b 0 _ _ (unit_diff hq ne) (zero_dvd_iff.mpr (ax _ xz cz))
      (zero_dvd_iff.mpr (ax _ xw cw))
    simp only [zero_dvd_iff] at cd ab
    simp [ab,cd] at n
  let V := S\E
  have cap : S.card≤ V.card+E.card := Finset.card_le_card_sdiff_add_card
  have nz (z:K) (hz:z∈V) : c+C (z^q)*d≠0 := by
    obtain ⟨m,r⟩ := Finset.mem_sdiff.mp hz
    exact fun e => r (Finset.mem_filter.mpr ⟨m,e⟩)
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0< V.card by omega)
  obtain ⟨g,A,D,gn,cp,ag,dg⟩ :=
    split_pair (A:=a+C (w^q)*b) (B:=c+C (w^q)*d) (Or.inr (nz w hw))
  refine ⟨V,Finset.sdiff_subset,by omega,A,D,cp,?_⟩
  intro z hz
  have ad := (eq_neg_of_add_eq_zero_left zero).trans (CharTwo.neg_eq _)
  have old := eq z (Finset.mem_sdiff.mp hz).1
  apply mul_left_cancel₀ gn
  rw [mul_left_comm g (u z),mul_left_comm g (β z),←ag,←dg]
  apply mul_left_cancel₀ (nz z hz)
  linear_combination (c+C (w^q)*d)*old + β z*(C (w^q)-C (z^q))*ad

theorem scalar {a b u β:K[X]} (cp:IsCoprime a b) (eq:u*b=β*a)
    (bn:β≠0) (gd:∀e:K[X],e∣u → e∣β → e.natDegree≤12309) :
    ∃m:K[X],m.natDegree≤12309 ∧ u=m*a ∧ β=m*b := by
  have x : b∣β := cp.symm.dvd_of_dvd_mul_right ⟨u,by rw [mul_comm b,eq]⟩
  obtain ⟨m,e⟩ := x
  have b0 : b≠0 := by intro n;exact bn (by rw [e,n,zero_mul])
  have ua : u=m*a := by
    apply mul_right_cancel₀ b0
    rw [eq,e];ring
  have ba : β=m*b := e.trans (mul_comm _ _)
  exact ⟨m,gd m ⟨a,ua⟩ ⟨b,ba⟩,ua,ba⟩

end Mob47

theorem mobius_ab47 (hq:q=1∨q=2) {U:Finset K} (hs:2000000000≤ U.card)
    (u β:K→ K[X]) (bn:∀z∈U,β z≠0) (ud:∀z∈U,(u z).natDegree≤85450)
    (bd:∀z∈U,(β z).natDegree≤85450)
    (gd:∀z∈U,∀e:K[X], e∣u z → e∣β z → e.natDegree≤12309)
    (det:∀ w:Fin 4→ K,(∀i,w i∈U) → (Matrix.of fun i : Fin 4 =>
      ![u (w i),C ((w i)^q)*u (w i),β (w i),C ((w i)^q)*β (w i)]).det=0) :
    ∃ V⊆U,1000000000≤ V.card ∧ ∃ a b c d:K[X],∃m:K→ K[X],
      (∀z∈V,(m z).natDegree≤12309 ∧ u z=m z*(a+C (z^q)*b) ∧ β z=m z*(c+C (z^q)*d)) ∧
      ((b=0 ∧ d=0) ∨ a*d+b*c≠0) := by
  obtain ⟨a,b,c,d,ne,cap,e⟩ := Mob47.kernel47 (q:=q) ud bd det
  by_cases zero : a*d+b*c=0
  · obtain ⟨V,vu,size,A,D,cp,eq⟩ := Mob47.project hq hs bn ne zero e
    have pt (z:K) (hz:z∈V) := Mob47.scalar cp (eq z hz) (bn z (vu hz)) (gd z (vu hz))
    choose! m md ma mb using pt
    refine ⟨V,vu,size,A,0,D,0,m,?_,Or.inl ⟨rfl,rfl⟩⟩
    intro z hz
    simp only [mul_zero,add_zero]
    exact ⟨md z hz,ma z hz,mb z hz⟩
  have good : Mob47.Good q U u β (a*d+b*c).natDegree := ⟨a,b,c,d,zero,rfl,e⟩
  obtain ⟨a0,b0,c0,d0,n0,dd,pr,ee⟩ := Mob47.primitive good
  obtain ⟨V,vu,size,cp⟩ := Mob47.generic hq U n0 pr
  have pt (z:K) (hz:z∈V) :=
    Mob47.scalar (cp z hz) (ee z (vu hz)) (bn z (vu hz)) (gd z (vu hz))
  choose! m md ma mb using pt
  exact ⟨V,vu,by omega,a0,b0,c0,d0,m,fun z hz => ⟨md z hz,ma z hz,mb z hz⟩,Or.inr n0⟩

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i : K →+* F}
variable {g : s.Square} {p : Parts (s:=s) r} (b : Batch g p i)

section
theorem sumA {J:Type*} (x:F) (P : J → K[X]) (V:Finset J) (n:ℤ)
    (e : ∀j∈V,At4 i x (P j) n) : At4 i x (∑j∈V,P j) n := by
  induction V using Finset.induction_on with
  | empty => intro h;simp at h
  | @insert a V ha ih =>
    rw [Finset.sum_insert ha]
    exact (e a (Finset.mem_insert_self _ _)).add (ih fun j hj=>e j (Finset.mem_insert_of_mem hj))

theorem detA (x:F) (R:Matrix (Fin 4) (Fin 4) K[X]) (n:ℤ)
    (e : ∀j,At4 i x (R j 0) n) (h : ∀j,At4 i x (R j 1) n) :
    At4 i x R.det (2*n) := by
  rw [Matrix.det_apply']
  apply sumA
  intro σ _
  rw [Fin.prod_univ_four]
  apply At4.weaken ((a40 i x _).mul ((((e _).mul (h _)).mul (a40 i x _)).mul (a40 i x _)))
  omega

def mat (w : Fin 4→ K) (a:K→ K[X]) :=
    Matrix.of fun j : Fin 4 =>
      ![a (w j),C ((w j)^q)*a (w j),b.β (w j),C ((w j)^q)*b.β (w j)]

theorem ua {z:K} (h:z∈b.W) : b.u z=b.A z+b.k.m*b.β z := by
  rw [b.ue h,b.ae h,b.βe h];rfl

theorem au {z:K} (h:z∈b.W) : b.A z=b.u z+b.k.m*b.β z := by
  rw [b.ua h,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem shear (w:Fin 4→ K) (hw:∀j,w j∈b.W) :
    (b.mat w b.u).det = (b.mat w b.A).det := by
  let R:=b.mat w b.A
  let L:=R.updateCol 0 fun j=>R j 0+b.k.m • R j 2
  have d0 : L.det=R.det := Matrix.det_updateCol_add_smul_self R (by decide : (0:Fin 4)≠2) _
  have d1 := Matrix.det_updateCol_add_smul_self L (by decide : (1:Fin 4)≠3) b.k.m
  refine Eq.trans ?_ (d1.trans d0)
  congr 1
  ext j k : 1
  fin_cases k <;> simp [L,R,mat,Matrix.updateCol_apply,b.ua (hw j),-map_pow] <;> ring

theorem det_bound (w:Fin 4→ K) (hw:∀j,w j∈b.W)
    (n:ℕ) (maxb:∀z∈b.W,(b.β z).natDegree≤ n) :
    (b.mat w b.A).det.natDegree≤2*85450+2*n := by
  rw [←b.shear w hw]
  apply (det_degree _ ![85450,85450,n,n] ?_).trans
  · simp [Fin.sum_univ_four];omega
  intro j k
  have d:=b.udg (hw j)
  have e:=maxb _ (hw j)
  fin_cases k <;> simp [mat,-map_pow] 
  · exact d
  · exact natDegree_mul_le.trans (by rw [natDegree_C];omega)
  · exact e
  · exact natDegree_mul_le.trans (by rw [natDegree_C];omega)

theorem det_v (w:Fin 4→ K) (hw:∀j,w j∈b.W)
    (dn:(b.mat w b.A).det≠0) {z:K} (hz:z∈b.W) (x:F) (h:0< v4 i x b.T) :
    4*(v4 i x (b.row z hz).Δ+v4 i x (loc (Twin.triple49 (b.row z hz).D))) ≤ 4*v4 i x (b.mat w b.A).det + 2*v4 i x b.B := by
  let n:ℤ:=(2*(v4 i x (b.row z hz).Δ+v4 i x (loc (Twin.triple49 (b.row z hz).D)))-v4 i x b.B+3)/4
  have c (j:Fin 4) : At4 i x (b.A (w j)) n := by
    apply (a4 _ _ _).weaken
    have := b.inside52 hz (hw j) x h
    unfold n
    omega
  have e:=detA (i:=i) x (b.mat w b.A) n c
    (fun j=> ((a40 i x (C ((w j)^q))).mul (c j)).weaken (by omega)) dn
  unfold n at e
  omega
end
section
theorem det_clear (w:Fin 4→ K) (hw:∀j,w j∈b.W) (z:K) :
    g.t∣(b.mat w b.A).det*p.FF z ∧ g.t∣(b.mat w b.A).det*p.dd g z := by
  let R:=b.mat w b.A
  let V:=![g.h 0+p.B 0,g.h 1+p.B 1,p.A 0,p.A 1]
  have e (j:Fin 4) : g.t∣R j ⬝ᵥ V := by
    have d:= (b.row _ (hw j)).first.1
    rw [←b.ae (hw j),←b.βe (hw j)] at d
    convert d using 1
    simp [R,V,dotProduct,Fin.sum_univ_four,mat,Parts.FF,Parts.dd,Parts.BB,hz,part,-map_pow]
    ring
  choose B he using e
  have div (j:Fin 4) : g.t∣R.det*V j := ⟨_,cramer_value R B V g.t he j⟩
  constructor
  · convert dvd_add (div 2) (dvd_mul_of_dvd_right (div 3) (C (z^q))) using 1
    simp [V,R,Parts.FF,part,-map_pow];ring
  · convert dvd_add (div 0) (dvd_mul_of_dvd_right (div 1) (C (z^q))) using 1
    simp [V,R,Parts.BB,Parts.dd,hz,part,-map_pow];ring

theorem triple_det51 (w:Fin 4→ K) (hw:∀j,w j∈b.W)
    (dn:(b.mat w b.A).det≠0) {z:K} (hzw:z∈b.W) (x:F)
    (ht:0<v4 i x (loc (Twin.triple49 (b.row z hzw).D))) (em:v4 i x (b.row z hzw).E≤4) :
    (v4 i x (b.row z hzw).E=3 → 4≤v4 i x (b.mat w b.A).det) ∧ ∃L:K[X],L≠0 ∧ v4 i x L+1≤v4 i x (b.mat w b.A).det ∧
      g.t∣L*p.FF z ∧ g.t∣L*p.dd g z := by
  let R:=b.mat w b.A
  obtain ⟨j,_,xj⟩:=vloc i x ht
  let ℓ:K[X]:=X-C (BinaryIRSProfile.domain j)
  have ln:ℓ≠0:=X_sub_C_ne_zero _
  have lv:0<v4 i x ℓ:=by
    apply (vroot i x ln).mpr
    rw [xj,veval]
    simp [ℓ]
  have lift (P:K[X]) (hp:1≤v4 i x P):ℓ∣P:=by
    by_cases np:P=0
    · rw [np]; exact dvd_zero _
    have vv:=(vroot i x np).mp (by omega)
    rw [xj,veval] at vv
    apply Polynomial.dvd_iff_isRoot.mpr
    unfold IsRoot
    exact i.injective (by simpa using vv)
  have d0 (k:Fin 4):ℓ∣R k 0:=lift _ (b.triple_first52 hzw (hw k) x ht em)
  have d1 (k:Fin 4):ℓ∣R k 1:=dvd_mul_of_dvd_right (d0 k) (C ((w k)^q))
  have ld1:ℓ∣R.det:=by
    rw [Matrix.det_apply']
    apply Finset.dvd_sum
    intro σ _
    apply dvd_mul_of_dvd_right
    rw [Fin.prod_univ_four]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (d0 _) _) _) _
  have lx : v4 i x (b.row z hzw).E=3 → 4≤v4 i x R.det:=by
    intro ex
    have d2 (k:Fin 4):ℓ∣R k 2:=lift _ (b.triple_row51 hzw (hw k) x ht ex).2.2
    have d3 (k:Fin 4):ℓ∣R k 3:=dvd_mul_of_dvd_right (d2 k) (C ((w k)^q))
    have ld:ℓ ^ 4 ∣ R.det:=by
      rw [Matrix.det_apply', show ℓ^4=ℓ*ℓ*ℓ*ℓ by ring]
      apply Finset.dvd_sum
      intro σ _
      apply dvd_mul_of_dvd_right
      rw [Fin.prod_univ_four]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (d2 _)) (d3 _)
    have hdeg := vdvd i x dn ld
    rw [vpow i x ln] at hdeg
    norm_num at hdeg;unfold R;omega
  refine ⟨lx,?_⟩
  obtain ⟨L,hL⟩:ℓ∣R.det:=ld1
  have Ln:L≠0:=right_ne_zero_of_mul (show ℓ*L≠0 by rw [←hL]; exact dn)
  have vdown:v4 i x L+1≤v4 i x R.det:=by rw [hL,vmul i x ln Ln];omega
  refine ⟨L,Ln,vdown,?_⟩
  let V:=![g.h 0+p.B 0,g.h 1+p.B 1,p.A 0,p.A 1]
  have e (k:Fin 4) : g.t∣R k ⬝ᵥ V := by
    have d:= (b.row _ (hw k)).first.1
    rw [←b.ae (hw k),←b.βe (hw k)] at d
    convert d using 1
    simp [R,V,dotProduct,Fin.sum_univ_four,mat,Parts.FF,Parts.dd,Parts.BB,hz,part,-map_pow]
    ring
  choose B he using e
  have div (k:Fin 4):g.t∣L*V k:=by
    obtain ⟨u,hu⟩:=cramer_col R B ℓ d0 d1 k
    have eq:=cramer_value R B V g.t he k
    rw [hL,hu,mul_assoc,mul_left_comm g.t ℓ] at eq
    exact ⟨u,mul_left_cancel₀ ln eq⟩
  constructor
  · convert dvd_add (div 2) (dvd_mul_of_dvd_right (div 3) (C (z^q))) using 1
    simp [V,Parts.FF,part,-map_pow];ring
  · convert dvd_add (div 0) (dvd_mul_of_dvd_right (div 1) (C (z^q))) using 1
    simp [V,Parts.BB,Parts.dd,hz,part,-map_pow];ring

theorem det_zero (w:Fin 4→ K) (hw:∀j,w j∈b.W) : (b.mat w b.u).det=0 := by
  rw [b.shear w hw]
  by_contra dn
  have := b.card
  obtain ⟨z,hz,maxb⟩:=Finset.exists_max_image b.W (fun z=>(b.β z).natDegree)
    (Finset.card_pos.mp (by omega))
  obtain ⟨fd,gd⟩:=b.det_clear w hw z
  exact b.lose1 hz _ dn (b.det_bound w hw _ maxb) fd gd (b.triple_det51 w hw dn hz)
    (b.det_v w hw dn hz)

structure Pen (b : Batch g p i) where
  V : Finset K
  sub : V⊆b.W
  size : 1000000000≤ V.card
  a0 : K[X]
  a1 : K[X]
  c0 : K[X]
  c1 : K[X]
  L : K→ K[X]
  ld : ∀z∈V,(L z).natDegree≤12309
  ae : ∀z∈V,b.A z=L z*(a0+C (z^q)*a1)
  ce : ∀z∈V,b.β z=L z*(c0+C (z^q)*c1)
  kind : (a1=0 ∧ c1=0) ∨ a0*c1+a1*c0≠0

theorem pencil (hq:q=1∨q=2) : Nonempty (Pen b) := by
  have gd (z:K) (hz:z∈b.W) (e:K[X]) (da:e∣b.u z) (db:e∣b.β z) : e.natDegree≤12309 := by
    rw [b.ue hz] at da
    rw [b.βe hz] at db
    exact ((b.row z hz).ldiv _ _ da db).1
  obtain ⟨V,sub,sz,a,d,c,e,L,eq,k⟩ := mobius_ab47 hq b.card b.u b.β (fun _=>b.βn)
    (fun _=>b.udg) (fun _=>b.βdg) gd b.det_zero
  refine ⟨⟨V,sub,sz,a+b.k.m*c,d+b.k.m*e,c,e,L,fun z hz=>(eq z hz).1,?_,
    fun z hz=>(eq z hz).2.2,?_⟩⟩
  · intro z hz
    rw [b.au (sub hz),(eq z hz).2.1,(eq z hz).2.2]
    ring
  · rcases k with ⟨kd,ke⟩|ne
    · left;simp [kd,ke]
    · right
      intro h;apply ne
      linear_combination h-b.k.m*c*e*CharTwo.two_eq_zero (R:=K[X])
end
end Batch
end Square
end Span47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} {f : Family47 S q}
noncomputable section
namespace Span47
variable {s : f.Span47}
namespace Square
variable (g : s.Square) {r : f.Rich} (p : Parts (s:=s) r)

open B6407NativeLabelAssembly

namespace Parts
theorem Wlin (m n v:K[X]) (e:m*g.h 0+n*g.h 1=g.t*v) :
    (m*p.A 0+n*p.A 1)^4+Ndom*(m*p.B 0+n*p.B 1)^4=
    g.t^2*(Ndom*g.t^2*v^4+r.l*(m^4*s.v 0+n^4*s.v 1)) := by
  have hh:=congrArg (fun x:K[X]=>x^4) e
  change (m*g.h 0+n*g.h 1)^4=(g.t*v)^4 at hh
  rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2] at hh
  have eq (j:Fin 2) := p.eq j
  simp only [W,g.dn,g.flat] at eq
  rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2,←r.hl]
  rw [←r.hl] at eq
  linear_combination -m^4*eq 0-n^4*eq 1+f.H*r.l*hh

theorem vanish {z:K} (y:AbRow g p z) (m n:K[X]) {d:ℕ} (md:m.natDegree≤d)
    (nd:n.natDegree≤d) (B:K[X]) (bn:B≠0) (κ:ℕ)
    (br:∀i,(B*s.V i).natDegree+2*r.l.natDegree≤4194300+4*κ)
    (charge:4*d+4*κ+2*r.l.natDegree≤2097155+B.natDegree)
    (dvd:g.t∣m*g.h 0+n*g.h 1) :
    m*p.B 0+n*p.B 1=0 ∧ m*p.A 0+n*p.A 1=0 := by
  obtain ⟨v,e⟩:=dvd
  have d0:=congrArg derivative (p.Wlin g m n v e)
  rw [derivative_add,derivative_fourth,zero_add,derivative_mul,derivative_fourth,
    mul_zero,add_zero,derivative_mul (f:=g.t^2),derivative_square,zero_mul,zero_add] at d0
  have mu : IsUnit Ndom.derivative := by
    rw [y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
  have dl : g.t^2∣(m*p.B 0+n*p.B 1)^4 := mu.dvd_mul_left.mp ⟨_,d0⟩
  have vz : m*p.B 0+n*p.B 1=0 := by
    by_contra nz
    have deg:=natDegree_le_of_dvd dl (pow_ne_zero _ nz)
    rw [natDegree_pow,natDegree_pow] at deg
    have d0 (j:Fin 2) : 4*(p.B j).natDegree+4*d+1 ≤ 2*g.t.natDegree := by
      by_cases vv:p.B j=0
      · rw [vv,natDegree_zero]
        by_contra! h
        have me (i:Fin 2) : p.B i=0 := by
          by_contra n
          have b:=p.bdegree48 g B κ bn br i n
          omega
        exact y.bb (by simp [BB,part,me])
      have b:=p.bdegree48 g B κ bn br j vv
      omega
    have e0:=d0 0
    have e1:=d0 1
    have f0:=natDegree_mul_le (p:=m) (q:=p.B 0)
    have f1:=natDegree_mul_le (p:=n) (q:=p.B 1)
    have c:=natDegree_add_le (m*p.B 0) (n*p.B 1)
    omega
  refine ⟨vz,?_⟩
  apply mul_right_cancel₀ y.bb
  rw [zero_mul,BB,part]
  linear_combination (p.A 0+C (z^q)*p.A 1)*vz+(m*C (z^q)-n)*p.pair_AB g 0 1
end Parts

end Square
end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
