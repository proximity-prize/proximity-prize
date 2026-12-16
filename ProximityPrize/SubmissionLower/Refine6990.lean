import ProximityPrize.SubmissionLower.Tight6990
namespace Research6966.Leaf6990
open K1_14 K1_14_1 K1_14_3 Polynomial Finset
set_option maxHeartbeats 1800000
theorem refine_control {e a c b h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2390 ≤ h) (hi : h ≤ 2619)
    (parents : Finset Surface) (live : parents.Nonempty) (geo : ∀ q ∈ parents, Parent q)
    (pass : ∀ q ∈ parents, TerminalBanks.Pass Crt word 179526 ⟨2978,4145,900,504000⟩ q)
    {f : Equation} (pr : ProjectedProduct parents f) (deg : e ≤ f.natDegree)
    (gap : c + 27 = e) {G : Pade.Row K1_14_3.SeedField} (gp : G.primitive) (ga : G.graphDegree = a)
    (native : PadeNativeQuotient.Native G)
    (physical : HelperPhysicalModel.Model Crt native.poly)
    (coarse : Pade.Controls (G.map (algebraMap K1_14_3.SeedField Pade.Native.Sep)) (Pade.Native.sheets parents) c)
    (cert : Covers e a b) :
    Pade.Controls (G.map (algebraMap K1_14_3.SeedField Pade.Native.Sep)) (Pade.Native.sheets parents) b := by
  classical
  by_contra bad
  obtain ⟨n,low,high,take⟩ := Mix86.select6990 parents live geo pr deg (by omega) G gp ga coarse bad
  obtain ⟨x,y,many,hx,hy,good⟩ := cert n (by omega) high
  obtain ⟨s,o,v,sn,onum,dis,hit,away⟩ := take x y hx hy
  exact excluded (entry e a) (by omega) lo hi (by decide)
    (by change 900 < 131071 - 2619; decide)
    (by change 4055 * (131071 - 2390) ≤ 2920 * 179526; decide)
    (by change 2920 * 179526 < K1.p; decide) (by change 0 < 2920 * 179526; decide)
    broad_rank (by change 252000 + 252000 ≤ 504000; decide) (show 0 < e by omega) good
    Crt word (by unfold TerminalBanks.inside; simp only [entry, broad, Case.shape]; decide)
    geo pass pr deg gp ga native physical (Nat.zero_le _) (Nat.zero_le _)
    s o v sn onum dis many hit away
#print axioms refine_control
end Research6966.Leaf6990
