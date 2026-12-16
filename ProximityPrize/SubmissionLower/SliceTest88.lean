import ProximityPrize.SubmissionLower.SliceCost88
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

