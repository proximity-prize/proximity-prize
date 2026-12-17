import ProximityPrize.SubmissionLower.Proof07Charts
import ProximityPrize.SubmissionLower.SliceRank88
import ProximityPrize.SubmissionLower.Bound86

section MergedSliceCost88

/-! If all affordable witnesses have been excluded, then the part of a
layer in each successively lower index range is divisible by a higher
power. Use that power on the next projection. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
namespace Koala6979.Part41.Slices88
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Proof07 (dot)
open Proof07.Prefix (simplexFast)

structure Book where
  a:Shape
  b:Shape
  fee:ℕ
  feeB:ℕ
  unit:ℕ

def Exceed (v x w:Shape) (k n unit fee:ℕ):Prop :=
  k*unit + n*dot v x ≤ n*fee + dot v w

def limit (v x:Shape) (k d s unit fee:ℕ):ℕ:=
  let n:=cond (Nat.ble fee (dot v x)) d (d+s)
  (k*unit + n*dot v x - (n*fee + v.b*32160 + v.t*4320 + 1))/v.j

theorem limit_good (v x w:Shape) (k n d s unit fee:ℕ)
    (hw:InBox w bank) (lo:d≤n) (hi:n≤d+s)
    (h:0 < limit v x k d s unit fee) (hle:w.j ≤ limit v x k d s unit fee) :
    ¬ Exceed v x w k n unit fee:=by
  let m:=cond (Nat.ble fee (dot v x)) d (d+s)
  have aux:n*fee + m*dot v x ≤ m*fee + n*dot v x:=by
    unfold m
    by_cases h0:fee≤dot v x
    · rw [Nat.ble_eq.mpr h0,Bool.cond_true]
      have h1:=Nat.mul_le_mul_left (n-d) h0
      rw [Nat.sub_mul,Nat.sub_mul] at h1
      have h2:=Nat.mul_le_mul_right fee lo
      have h3:=Nat.mul_le_mul_right (dot v x) lo
      omega
    · rw [show Nat.ble fee (dot v x)=false from Bool.eq_false_iff.mpr (fun z=>h0 (Nat.ble_eq.mp z)),Bool.cond_false]
      have h1:=Nat.mul_le_mul_left (d+s-n) (le_of_not_ge h0)
      rw [Nat.sub_mul,Nat.sub_mul] at h1
      have h2:=Nat.mul_le_mul_right (dot v x) hi
      have h3:=Nat.mul_le_mul_right fee hi
      omega
  have pos:0<v.j:=by
    by_contra! hz
    unfold limit at h
    rw [Nat.eq_zero_of_le_zero hz,Nat.div_zero] at h
    omega
  have hr:= (Nat.le_div_iff_mul_le pos).mp hle
  change w.j*v.j ≤ k*unit + m*dot v x - (m*fee + v.b*32160 + v.t*4320 + 1) at hr
  have hp:= (Nat.le_div_iff_mul_le pos).mp h
  change 1*v.j ≤ k*unit + m*dot v x - (m*fee + v.b*32160 + v.t*4320 + 1) at hp
  rw [mul_comm] at hr
  have hb:=Nat.mul_le_mul_left v.b (show w.b≤32160 from hw.1)
  have ht:=Nat.mul_le_mul_left v.t (show w.t≤4320 from hw.2.2)
  intro z
  change k*unit + n*dot v x ≤ n*fee + (v.b*w.b + v.j*w.j + v.t*w.t) at z
  omega

variable {F ι:Type*} [Field F]

private theorem exact_below {f W:Jets F} {a:ℕ} (h: ¬ f ^ a ∣ W) :
    ∃ b < a,∃ R:Jets F,W = f ^ b * R ∧ ¬ f ∣ R:=by
  induction a with
  | zero => exact (h (by rw [pow_zero]; exact one_dvd _)).elim
  | succ a ih =>
    by_cases ha:f ^ a ∣ W
    · obtain ⟨R,hR⟩:=ha
      refine ⟨a,Nat.lt_succ_self _,R,hR,?_⟩
      rintro ⟨z,hz⟩
      exact h ⟨z,by rw [hR,hz,pow_succ,mul_assoc]⟩
    · obtain ⟨b,hb,hR⟩:=ih ha
      exact ⟨b,Nat.lt_succ_of_lt hb,hR⟩

def cost0 (x:Shape) (j d:ℕ):ℕ:=
  Nat.min (simplexFast (32160-d*x.b)) (narrow89 x d ⟨32160,j,4320⟩)

def side (A:Book) (x:Shape) (k j d s:ℕ):ℕ:=
  Nat.min j (Nat.min (limit A.a x k d s A.unit A.fee) (limit A.b x k d s A.unit A.feeB))

def slices (A:Book) (x:Shape) (hi k s:ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,j,d => cost0 x j d
  | z+1,j,d =>
    let q:=side A x k j d s
    -- A negative residual cap makes the inner set empty, so this slice cannot help.
    if q=0 ∨ q<d*x.j ∨ 32160<d*x.b ∨ 4320<d*hi then cost0 x j d else
      Nat.min (cost0 x j d)
        (narrow89 x d ⟨32160,j,4320⟩ - low89 ⟨x.b,x.j,hi⟩ d ⟨32160,q,4320⟩ +
          slices A x hi k s z q (d+s+1))

def Hard (A:Book) (x:Shape) (k:ℕ) (f:Jets F) (V:Submodule F (Jets F)):Prop:=
  ∀ W ∈ V,W≠0 → ∀ n R,W=f^n*R → ¬f∣R →
    Exceed A.a x (shape4 W) k n A.unit A.fee ∨ Exceed A.b x (shape4 W) k n A.unit A.feeB

theorem slice_bound {A:Book} {x:Shape} {hi k s z j d:ℕ} {f:Jets F} {V:Submodule F (Jets F)}
    (box:V≤Box4Submodule F 32160 j 4320) (hj:j≤13920)
    (hard:Hard A x k f V) (hf:f≠0)
    (hb':x.b≤(shape4 f).b) (hj':x.j=(shape4 f).j)
    (hlow:x.t≤(shape4 f).t) (hhigh:(shape4 f).t≤hi)
    (hd:∀ W∈V,f^d∣W) : Module.finrank F V ≤ slices A x hi k s z j d:=by
  induction z generalizing V j d with
  | zero =>
    rw [slices,cost0,Nat.min_eq_min]
    apply le_min
    · refine (simplex88 (x:=⟨32160,j,4320⟩) box d f hf hd).trans ?_
      rw [←Proof07.Prefix.choose_eq,←Proof07.Prefix.choose_eq]
      exact Nat.choose_le_choose _ (Nat.add_le_add_right
        (Nat.sub_le_sub_left (Nat.mul_le_mul_left d hb') _) _)
    · exact multiples89 (cut:=⟨32160,j,4320⟩) box hf ⟨hb',hj'.le,hlow⟩ hd
  | succ z ih =>
    have base:Module.finrank F V ≤ cost0 x j d:=by
      rw [cost0,Nat.min_eq_min]
      apply le_min
      · refine (simplex88 (x:=⟨32160,j,4320⟩) box d f hf hd).trans ?_
        rw [←Proof07.Prefix.choose_eq,←Proof07.Prefix.choose_eq]
        exact Nat.choose_le_choose _ (Nat.add_le_add_right
          (Nat.sub_le_sub_left (Nat.mul_le_mul_left d hb') _) _)
      · exact multiples89 (cut:=⟨32160,j,4320⟩) box hf ⟨hb',hj'.le,hlow⟩ hd
    let q:=side A x k j d s
    rw [slices]
    split
    · exact base
    rename_i skip
    have np:q≠0:=fun he=>skip (Or.inl he)
    rw [Nat.min_eq_min]
    refine le_min base ?_
    have specs:q≤j ∧ q≤limit A.a x k d s A.unit A.fee ∧ q≤limit A.b x k d s A.unit A.feeB:=by
      simp only [q,side,Nat.min_eq_min]
      omega
    let U:=V ⊓ Box4Submodule F 32160 q 4320
    refine le_trans (step88 (U:=⟨32160,j,4320⟩) box d f hf hd ⟨32160,q,4320⟩
      ⟨le_rfl,specs.1,le_rfl⟩ _ _ _ _ hb' hj' hlow hhigh) (Nat.add_le_add_left ?_ _)
    refine ih (V:=U) inf_le_right (specs.1.trans hj) (fun W hW => hard W hW.1) ?_
    intro W hW
    by_contra hn
    obtain ⟨n,hn',R,hR,hr⟩:=exact_below hn
    have low:d≤n:=by
      by_contra! h
      have hh:=(pow_dvd_pow f h).trans (hd W hW.1)
      rw [hR,pow_succ] at hh
      exact hr ((mul_dvd_mul_iff_left (pow_ne_zero n hf)).mp hh)
    have hcut:=mem_box4Submodule_iff.mp hW.2
    have hw:InBox (shape4 W) bank:=⟨hcut.1,hcut.2.1.trans (specs.1.trans hj),hcut.2.2⟩
    have pos:0<q:=Nat.pos_of_ne_zero np
    have hz:W≠0:=fun h=>hn (by rw [h];exact dvd_zero _)
    rcases hard W hW.1 hz n R hR hr with l|r
    · exact limit_good _ _ _ _ _ _ _ _ _ hw low (Nat.le_of_lt_succ hn')
        (pos.trans_le specs.2.1) (hcut.2.1.trans specs.2.1) l
    exact limit_good _ _ _ _ _ _ _ _ _ hw low (Nat.le_of_lt_succ hn')
      (pos.trans_le specs.2.2) (hcut.2.1.trans specs.2.2) r

end
end Koala6979.Part41.Slices88

end MergedSliceCost88

section MergedSliceTest88
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Koala6979.Part41.Slices88
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
variable {F ι:Type*} [Field F]
def test88 (r sh:ℕ) (c:ℕ → ℕ) (k s z:ℕ) : Bool :=
  decide (0 < k ∧ k ≤ r ∧ c (k+z*s) = 0 ∧
    3*k*supportSize + (k+2)*c k + 3*sum86 c k s z <
    3*(SM86 - sh*supportSize) + (k+2)*supportSize)

private theorem add_prefix86 {n:ℕ → ℕ} (hn:Antitone n) (k s:ℕ) :
    prefixMass n (k+s) ≤ prefixMass n k + s*n (k+1):=by
  induction s with
  | zero => simp
  | succ a ih =>
    have h:=hn (show k+1 ≤ k+a+1 by omega)
    rw [Nat.add_succ, Nat.succ_mul]
    unfold prefixMass at *
    rw [sum_range_succ]
    omega

private theorem add_sum86 {n c:ℕ → ℕ} (hn:Antitone n) {k:ℕ}
    (hk:0 < k) (hc:∀ i,0 < i → n i ≤ c i) (s z:ℕ) :
    prefixMass n (k+z*s) ≤ prefixMass n k + sum86 c k s z:=by
  induction z with
  | zero => simp [sum86]
  | succ a ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,sum86]
    have h:=Nat.mul_le_mul_left s (hc (k+a*s+1) (by omega))
    have:=add_prefix86 hn (k+a*s) s
    omega

theorem test_bad88 {r sh:ℕ} {n c:ℕ → ℕ} {k s z:ℕ} (hn:Antitone n) (h0:n 0=supportSize)
    (hl:Losses n r) (hs:∃ t, SM86 - sh*supportSize ≤ prefixMass n t)
    (hc:∀ i,0 < i → n i ≤ c i) (h:test88 r sh c k s z = true) : False:=by
  obtain ⟨t,ht⟩:=hs
  unfold test88 at h
  obtain ⟨hk,hk',hz,htest⟩:=of_decide_eq_true h
  have hpre:=prefix_bound hn (k:=k) (fun i hi=>hl i (hi.trans_le hk'))
  rw [h0] at hpre
  have hkc:=Nat.mul_le_mul_left (k+2) (hc k hk)
  have he:n (k+z*s)=0:=Nat.eq_zero_of_le_zero ((hc _ (by omega)).trans_eq hz)
  have hm:Monotone (prefixMass n):=fun _ _ hle=>sum_le_sum_of_subset (range_mono hle)
  have hh:=ht.trans (hm (Nat.le_add_left t (k+z*s)))
  have ha:=add_prefix86 hn (k+z*s) t
  have he' : n (k+z*s+1) = 0:=Nat.eq_zero_of_le_zero ((hn (Nat.le_succ _)).trans_eq he)
  rw [he',mul_zero] at ha
  have:=add_sum86 hn hk hc s z
  omega

variable {F ι:Type*} [Field F] (D:Surfaces F ι) {J:Columns}
def estimate (A:Book) (x:Shape) (hi u span steps k:ℕ):ℕ:=
  slices A x hi k span steps 13920 (k+1-u)

theorem impossible [CharP F K1.p] {J:Columns} {D E:Surfaces F ι}
    (hd:Down J) (hb:BankColumns J) (hcard:J.card=supportSize)
    {r sh:ℕ} (hl:Losses (ranks E J) r)
    (hs:∃ t, SM86 - sh*supportSize ≤ prefixMass (ranks E J) t)
    (sub:∀ k,layer E J k ≤ layer D J k)
    {u:ℕ} {f:Jets F} {x:Shape} {hi:ℕ}
    (hf:Irreducible f) (hp:f.totalDegree<K1.p)
    (hcommon:∀ W∈layer D J u,f∣W)
    (hxb:x.b≤(shape4 f).b) (hxj:x.j=(shape4 f).j)
    (hxt:x.t≤(shape4 f).t) (hhigh:(shape4 f).t≤hi)
    {A:Book} (hard:∀ k:ℕ,0<k → Hard A x k f (layer E J k))
    {span steps k s z:ℕ} (test:test88 r sh (estimate A x hi u span steps) k s z=true) : False:=by
  refine test_bad88 (ranks_anti E J) ((ranks_zero E J).trans hcard) hl hs ?_ test
  intro i h
  have pow:=forced_power D hd hb hf hp hcommon
  exact slice_bound (V:=layer E J i) (j:=13920) (s:=span) (z:=steps)
    (layer_box E hb i) le_rfl (hard i h) hf.ne_zero hxb hxj hxt hhigh
    (fun W hW=>pow i W (sub i hW))

end
end Koala6979.Part41.Slices88


end MergedSliceTest88
