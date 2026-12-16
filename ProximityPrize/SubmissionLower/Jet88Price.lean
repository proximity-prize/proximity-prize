import ProximityPrize.SubmissionLower.Jet88Count

noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

open K1 (K I node p)
open K1_14 (FX L Jet Equation atX liftPoly seedEmbedding graphEval jetAt)
open K1_14_3 (Surface ProjectedProduct SeedField)
open Research6966
open _root_.Research6966.PadeNativeQuotient (Native)
open _root_.Research6966.NativeGraphExceptional (den rhs)
open _root_.Research6966.NonlinearMarkRows (evaluate)
open _root_.Research6966.NonlinearMarkDegrees (cap)
open Research6969.NativeSurfaceCount (label label_fixed)
open Finset Polynomial
open scoped Classical BigOperators Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000


theorem single_mem {r s : ℕ} (hr : 0<r) (hs : 0<s) (i : Coord) :
    Finsupp.single i 1 ∈ pts 1 r s := by
  rcases i with _|(_|i) <;>
    simp [pts, mem_bidegreeExponents, Finsupp.some_single_none, Finsupp.some_single_some] <;> omega
private theorem total_cap {u:ℕ} {Q:Equation} (caps:∀ i,(Q.coeff i).totalDegree≤u) :
    cap (fun _=>1) u Q := by
  intro i
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  have d: m.degree≤u := (MvPolynomial.le_totalDegree hm).trans (caps i)
  simpa [Finsupp.weight_apply,Finsupp.degree_apply,Finsupp.sum] using d

/-- Price regular words on any nonzero ordinate equation over the native seeds. -/
theorem regular_equation {a₀ : P1.Words} {deleted : Finset I} {maxHeight agreement d U V:ℕ}
    {M:P1.ModelAt maxHeight a₀ deleted} {Γ T:Finset K} (F:P1.FamilyAt agreement M Γ)
    (sub:T⊆Γ) {H:Equation} (hn:H≠0)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree) (up:0<U)
    (hU:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (hV:∀ i,(H.coeff i).totalDegree≤V)
    (physical:(131071:ℤ)+M.overhead≤d) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (ode:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
      evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N))
    (on:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) H=0)
    (regular:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)≠0) :
    (T.card:ℚ) ≤ ((rate (G.graphDegree-1) U H.natDegree V:ℕ):ℚ)*price (Fintype.card I) d agreement^2 := by
  classical
  let r:=G.graphDegree-1
  have rp:1≤r:=by dsimp [r];omega
  have li : Function.Injective M.label := fun x y same=>sub_left_injective (b:=M.shift) same
  let encode (z:K):Coordinates r U:=MvPolynomial.monomialPoint
    (pts 1 r U) (node88 (label (M.label z)) (atX (F.scalar z)))
  have inject : Function.Injective encode := by
    intro z y same
    have eq:=MvPolynomial.monomialPoint_injective (fun i=>single_mem rp up i)
      (show encode z=encode y from same)
    exact li (seedEmbedding.injective (congrFun eq (some (some 0))))
  let W:=T.image encode
  let back:=Function.invFun encode
  have inverse (z:K):back (encode z)=z:=Function.leftInverse_invFun inject z
  have membership {x} (hx:x∈W) : back x∈T ∧ encode (back x)=x := by
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
    rw [inverse]
    exact ⟨hz,rfl⟩
  have fam {x} (hx:x∈W):back x∈Γ:=sub ((membership hx).1)
  obtain ⟨dy,ny⟩:=NativeGraphMarks.equation_degrees N gp
  have hdeg {x} (hx:x∈W) : (F.scalar (back x)).natDegree≤d := by
    rcases (F.mark _ (fam hx)).scalar_degree with zero|bnd
    · simp [zero]
    · change ((F.scalar (back x)).natDegree:ℤ)≤131071+M.overhead at bnd
      omega
  have pr : Prime N.poly := by
    let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α:=Equation)
    let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid Equation
    letI : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=Equation)
    exact (NativeWitnessBank.irreducible N gp).prime
  have counted:=Jet88.count rp up dp gap possible tame (den N) (rhs N) H dy
    (ny.trans (by dsimp [r];omega)) (total_cap (hU 1)) (total_cap (fun i=>by
      simpa [rhs,Polynomial.coeff_neg] using hU 0 i))
      (cylinder_prime (NativeGraphMarks.slope_degree N gp) pr)
      (NativeGraphExceptional.den_ne N gp) hn le_rfl (total_cap hV)
    W (fun x=>F.scalar (back x)) (fun x=>label (M.label (back x))) M.word
    (fun _ hx=>(membership hx).2.symm) (by
      intro x hx y hy eq
      have same:=F.distinct (fam hx) (fam hy) eq
      exact (membership hx).2.symm.trans ((congrArg encode same).trans (membership hy).2))
    (fun _ hx=>hdeg hx) (fun _ _=>label_fixed _)
    (fun _ hx=>ode _ ((membership hx).1)) (fun _ hx=>regular _ (membership hx).1)
    (fun _ hx=>on _ ((membership hx).1)) (by
      intro x hx
      let mark:=F.mark _ (fam hx)
      refine mark.bad.agreement.trans (card_le_card ?_)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,mark.scalar_hits i hi⟩)
  rwa [show W.card=T.card from card_image_of_injective _ inject] at counted

theorem price_equation {a₀ : P1.Words} {deleted : Finset I} {maxHeight agreement d U V:ℕ}
    {M:P1.ModelAt maxHeight a₀ deleted} {Γ T:Finset K} (F:P1.FamilyAt agreement M Γ)
    (sub:T⊆Γ) {H:Equation} (hn:H≠0)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree) (up:0<U)
    (hU:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (hV:∀ i,(H.coeff i).totalDegree≤V) (small:(2*G.graphDegree-1)*U<p)
    (physical:(131071:ℤ)+M.overhead≤d) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (ode:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
      evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N))
    (on:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) H=0) :
    (T.card:ℚ) ≤ ((2*G.graphDegree-1)*((p+1)*U):ℕ)+
      ((rate (G.graphDegree-1) U H.natDegree V:ℕ):ℚ)*price (Fintype.card I) d agreement^2 := by
  classical
  let ev (z:K):=evaluate (label (M.label z)) (atX (F.scalar z))
  let bad:=T.filter (fun z=>ev z (den N)=0)
  let good:=T\bad
  have goodsub:good⊆T:=sdiff_subset
  have ordinary z (hz:z∈good) : ev z (den N)≠0 :=
    fun zero=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨goodsub hz,zero⟩)
  have li : Function.Injective M.label := fun x y same=>sub_left_injective (b:=M.shift) same
  have badcap:=NativeGraphExceptional.singular_count N gp (fun _=>U)
    (fun j i z=>(MvPolynomial.degreeOf_le_totalDegree ..).trans (hU j i)) small bad _ li.injOn
    (fun z=>atX (F.scalar z)) (fun z h=>(mem_filter.mp h).2) (by
      intro z hz
      have eq:=ode z (mem_filter.mp hz).1
      rw [(mem_filter.mp hz).2,zero_mul] at eq
      exact eq.symm)
  have counted:=regular_equation F (goodsub.trans sub) hn N gp nonlinear up hU hV physical dp gap possible tame
    (fun z hz=>ode z (goodsub hz)) (fun z hz=>on z (goodsub hz)) ordinary
  have total:good.card+bad.card=T.card:=card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [←total,Nat.cast_add,add_comm (good.card:ℚ)]
  have singular : bad.card≤(2*G.graphDegree-1)*((p+1)*U) := by
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_comm U] using badcap
  exact add_le_add (by exact_mod_cast singular) counted

theorem price_owned {a₀ : P1.Words} {deleted : Finset I} {maxHeight agreement d U V:ℕ}
    {M:P1.ModelAt maxHeight a₀ deleted} {Γ T:Finset K} (F:P1.FamilyAt agreement M Γ)
    (sub:T⊆Γ) {S:Finset Surface} {H:Equation} (project:ProjectedProduct S H)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree) (up:0<U)
    (hU:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (hV:∀ i,(H.coeff i).totalDegree≤V) (small:(2*G.graphDegree-1)*U<p)
    (physical:(131071:ℤ)+M.overhead≤d) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (owned:∀ z∈T,∃ Q∈S,N.poly∈Q.asIdeal ∧ ∀ P∈Q.asIdeal,jetAt P (M.label z) (F.scalar z)=0) :
    (T.card:ℚ) ≤ ((2*G.graphDegree-1)*((p+1)*U):ℕ)+
      ((rate (G.graphDegree-1) U H.natDegree V:ℕ):ℚ)*price (Fintype.card I) d agreement^2 := by
  apply price_equation F sub project.primitive.ne_zero N gp nonlinear up hU hV small physical dp gap possible tame
  · intro z hz
    obtain ⟨Q,_,owner,mark⟩:=owned z hz
    exact NativeGraphMarks.mark_law N gp owner mark
  · intro z hz
    obtain ⟨Q,hQ,_,mark⟩:=owned z hz
    have h:=mark (C H) (project.vanishes Q hQ)
    simpa [K1_14.jetAt,evaluate,label,graphEval] using h



end Research6969.Jet88

