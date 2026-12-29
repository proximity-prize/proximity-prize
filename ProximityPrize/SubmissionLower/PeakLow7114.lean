import ProximityPrize.SubmissionLower.EdgeProof
import ProximityPrize.SubmissionLower.Paid
import ProximityPrize.SubmissionLower.Gate7101
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Aster71.Tests
open Layers
def taxBox7 : Trial := ⟨1500,27,10,73,[6, 3, 1]⟩
def taxBox7H : List (List Window) := [r103 2 0x82023782181563042423dac220043fc3be641a00f06a07,r103 1 0x220076a122c358c00788f04,r103 1 0x2200a86032a758c00a58f02,r103 1 0x2080cec8022e58c00e78f02,r103 1 0x2080f60701b658c01298f03,r103 1 0x20811e4aeb8f58c016b8f03,r103 1 0x208147bd54c158c01ad8f03,r103 1 0x208172847b9758c01ef8f04,r103 1 0x20819ec398f058c02318f04,r103 1 0x2081cc9b086a58c02738f04,r103 1 0x2081fc2864a658c02b58f05,r103 1 0x2083bc141ad258c02f78f05,r103 1 0x208467c014bb58c03398f05,r103 1 0x2084c1a6685158c037b8f06,r103 1 0x20851de2ba1d58c03bd8f06,r103 1 0x20857c8f141258c03ff8f06,r103 1 0x2085ddc3a70158c04418f07,r103 1 0x20864196da9558c04838f07,r103 1 0x2086a81d5eb058c04c58f07,r103 1 0x2087116a3dda58c05078f08,r103 1 0x20877d8ef08058c05498f08,r103 1 0x2087ec9b70ac58c058b8f08,r103 1 0x20885e9e4df758c05cd8f09,r103 1 0x2088d3a4c17f58c060f8f09,r103 1 0x20894bbac18d58c06518f09,r103 1 0x2089c6eb14e258c06938f0a,r103 1 0x220a453f657258c06d58f0a,r103 1 0x220b8b17f53558c07178f0a,r103 1 0x220c172d1b9158c07598f0b,r103 1 0x220ca6932da758c079b8f0b,r103 1 0x220d3950dbf358c07dd8f0b,r103 1 0x220dcf6c028158c081f8f0c,r103 1 0x220e68e9b6ae58c08618f0c,r103 1 0x220f05ce542c58c08a38f0c,r103 1 0x220fa61d894358c08e58f0d,r103 1 0x221049da624858c09278f0d,r103 1 0x2210f107546858c09698f0d,r103 1 0x22119ba647b158c09ab8f0e,r103 1 0x221249b8a07858c09ed8f0e,r103 1 0x2212fb3f481458c0a2f8f0e,r103 1 0x2213b03ab4fd58c0a718f0f,r103 1 0x221468aaf25658c0ab38f0f,r103 1 0x2215248fa6f058c0af58f0f,r103 1 0x2215e3e81bc158c0b378f10,r103 1 0x212120de6bb358c0e0d8f10,r103 1 0x2121c85ffcd558c0e0d8f10,r103 1 0x2122705f103d58c0e0d8f11,r103 1 0x212318dc6f0b58c0e0d8f11,r103 1 0x2123c1d8ce5c58c0e0d8f11,r103 1 0x21246b54d0fd58c0e0d8f12,r103 1 0x2125155108fc58c0e0d8f12,r103 1 0x2125bfcdf90858c0e0d8f12,r103 1 0x21266acc15b758c0e0d8f13,r103 1 0x2127164bc6a958c0e0d8f13,r103 1 0x2127c24d679158c0e0d8f13,r103 1 0x2128ddf84fba58c0e4f8f14]
def taxBox7F : List (List Window) := [r103 1 0x7201,r103 1 0x7202,r103 1 0x7202,r103 1 0x7202,r103 1 0x7203,r103 1 0x7203,r103 1 0x7203,r103 1 0x7204,r103 1 0x7204,r103 1 0x7204,r103 1 0x7205,r103 1 0x7205,r103 1 0x7205,r103 1 0x7206,r103 1 0x7206,r103 1 0x7206,r103 1 0x7207,r103 1 0x7207,r103 1 0x7207,r103 1 0x7208,r103 1 0x7208,r103 1 0x7208,r103 1 0x7209,r103 1 0x7209,r103 1 0x7209,r103 1 0x720a,r103 1 0x720a,r103 1 0x720a,r103 1 0x2086ed07674f46a0759720b,r103 1 0x20873c759ec546a079b720b,r103 1 0x20878d95b16946a07dd720b,r103 1 0x2087e06a5f4246a081f720c,r103 1 0x208834f5f9f446a0861720c,r103 1 0x20888b3a6b0d46a08a3720c,r103 1 0x2088e33939f746a08e5720d,r103 1 0x20893cf391a546a0927720d,r103 1 0x2089986a45eb46a0969720d,r103 1 0x2089f59dd88146a09ab720e,r103 1 0x208a548e7dc346a09ed720e,r103 1 0x208ab53c212346a0a2f720e,r103 1 0x208b17a6694d46a0a71720f,r103 1 0x208b7bccbc1046a0ab3720f,r103 1 0x208be1ae41ff46a0af5720f,r103 1 0x208c4949e9d646a0b377210,r103 1 0x208cb29e6b9d46a0b797210,r103 1 0x208d1daa4ba146a0bbb7210,r103 1 0x208d8a6bdd2b46a0bfd7211,r103 1 0x208df8e1450846a0c3f7211]
theorem taxBox7Valid : Taxed taxBox7 143 58 := Quick.taxTest.sound (M:=taxBox7H) (N:=taxBox7F) (by decide +kernel)
def boxTry12 : Trial := ⟨1670,8,12,105,[8, 3]⟩
def boxTry12H : List (List Window) := [r103 2 0x820156ebd7e177015e25c90220028e0b3a415401402309,r103 2 0x82035d1f6f697702ee25d3022005a51a1822e400784b04,r103 2 0x820453c6b14177052825e142200aa70a45751e00a58402,r103 1 0x2200e00d7d545dc00e79702,r103 1 0x20810a783dca5dc01299703,r103 1 0x208135f002825dc016b9703,r103 1 0x208162a025645dc01ad9703,r103 1 0x208190b09d8f5dc01ef9704,r103 1 0x2081c04657305dc02319704,r103 1 0x2081f1835d275dc02739704,r103 1 0x20822486f47e5dc02b59705,r103 1 0x2202596db5b75dc02f79705,r103 1 0x22029051a8325dc03399705,r103 1 0x208523378cfc5dc037b9706,r103 1 0x208586385c795dc03bd9706,r103 1 0x2085ebc239045dc03ff9706,r103 1 0x208653eef5915dc04419707,r103 1 0x2086bed695255dc04839707,r103 1 0x20872c8f5b015dc04c59707,r103 1 0x20879d2ddbff5dc05079708,r103 1 0x220810c510e05dc05499708,r103 1 0x2208876669335dc058b9708,r103 1 0x22090121dea65dc05cd9709,r103 1 0x22097e06086d5dc060f9709,r103 1 0x2209fe202e975dc06519709,r103 1 0x220a817c5d195dc0693970a,r103 1 0x220b082576675dc06d5970a,r103 1 0x220c667500d95dc0717970a,r103 1 0x220cfbc1c36a5dc0759970b,r103 1 0x220d948c5f595dc079b970b,r103 1 0x220e30dc9bbf5dc07dd970b,r103 1 0x220ed0b95f985dc081f970c,r103 1 0x220f7428bfce5dc0861970c,r103 1 0x22101b300c8d5dc08a3970c,r103 1 0x2210c5d3dddd5dc08e5970d,r103 1 0x221174181f7f5dc0927970d,r103 1 0x221226001c1c5dc0969970d,r103 1 0x2212db8e87be5dc09ab970e,r103 1 0x221394c5899d5dc09ed970e,r103 1 0x221451a6c54b5dc0a2f970e,r103 1 0x2215123363445dc0a71970f,r103 1 0x2215d66c18e15dc0ab3970f,r103 1 0x22169e512fc95dc0af5970f,r103 1 0x221769e28cd15dc0b379710,r103 1 0x2298391fb6675dc0b799710,r103 1 0x22990c07da7e5dc0bbb9710,r103 1 0x2299e299d4185dc0bfd9711,r103 1 0x229abcd4305a5dc0c3f9711,r103 1 0x229c76bf14405dc0c819711,r103 1 0x229d5dd900655dc0cc39712,r103 1 0x229e48a6b3c85dc0d059712,r103 1 0x229f3725c9a85dc0d479712,r103 1 0x22a02953a0bc5dc0d899713,r103 1 0x22a11f2d5e905dc0dcb9713,r103 1 0x22a218aff29a5dc0e0d9713,r103 1 0x22a315d819165dc0e4f9714,r103 1 0x22a416a25dab5dc0e919714,r103 1 0x22a51b0b1de05dc0ed39714,r103 1 0x22a6230e8b5f5dc0f159715,r103 1 0x23272ea8ae115dc0f579715,r103 1 0x23283dd566095dc0f999715]
def boxTry12F : List (List Window) := [r103 1 0x7c01,r103 1 0x7c02,r103 1 0x7c02,r103 1 0x7c02,r103 1 0x7c03,r103 1 0x7c03,r103 1 0x7c03,r103 1 0x7c04,r103 1 0x7c04,r103 1 0x7c04,r103 1 0x7c05,r103 1 0x7c05,r103 1 0x7c05,r103 1 0x7c06,r103 1 0x7c06,r103 1 0x7c06,r103 1 0x7c07,r103 1 0x7c07,r103 1 0x7c07,r103 1 0x7c08,r103 1 0x7c08,r103 1 0x7c08,r103 1 0x7c09,r103 1 0x7c09,r103 1 0x7c09,r103 1 0x7c0a,r103 1 0x7c0a,r103 1 0x7c0a,r103 1 0x220798a1deba4ce07597c0b]
theorem boxTry12OK : Rated boxTry12 151 63 := Quick.ratedTest.sound (M:=boxTry12H) (N:=boxTry12F) (by decide +kernel)
def last12 : Trial := ⟨1560,16,15,105,[6, 3]⟩
def last12H : List (List Window) := [r103 1 0x2200509f5a7858c00f08f07,r103 1 0x220078f654b458c00788f04,r103 1 0x2080aba8578658c00a58f02,r103 1 0x2080d2c36c3058c00e78f02,r103 1 0x2080fab1ba7758c01298f03,r103 1 0x208123a069ea58c016b8f03,r103 1 0x20814db88d5d58c01ad8f03,r103 1 0x2081791ff72e58c01ef8f04,r103 1 0x2081a5f98c8658c02318f04,r103 1 0x2081d4656d6f58c02738f04,r103 1 0x208204810fdc58c02b58f05,r103 1 0x2082366758c858c02f78f05,r103 1 0x20826a30b76f58c03398f05,r103 1 0x2084d64e2eb358c037b8f06,r103 1 0x208533a8b3f758c03bd8f06,r103 1 0x2085936ae6d558c03ff8f06,r103 1 0x2085f5acf16558c04418f07,r103 1 0x20865a8540dd58c04838f07,r103 1 0x2086c208958858c04c58f07,r103 1 0x20872c4a13ea58c05078f08,r103 1 0x2087995b56a758c05498f08,r103 1 0x2088094c810458c058b8f08,r103 1 0x20887c2c51af58c05cd8f09,r103 1 0x2088f208359258c060f8f09,r103 1 0x20896aec5a8d58c06518f09,r103 1 0x2089e6e3c1d258c06938f0a,r103 1 0x220a65f851d458c06d58f0a,r103 1 0x220bb016d38358c07178f0a,r103 1 0x220c3cf8c00558c07598f0b,r103 1 0x220ccd24f6d358c079b8f0b,r103 1 0x220d60a266e258c07dd8f0b,r103 1 0x220df7772a9158c081f8f0c,r103 1 0x220e91a8951358c08618f0c,r103 1 0x220f2f3b3f1d58c08a38f0c,r103 1 0x220fd03312e758c08e58f0d,r103 1 0x22107493577158c09278f0d,r103 1 0x22111c5ebb1e58c09698f0d,r103 1 0x2211c7975da058c09ab8f0e,r103 1 0x2212763ed94058c09ed8f0e,r103 1 0x221328564b8a58c0a2f8f0e,r103 1 0x2213ddde5d6058c0a718f0f,r103 1 0x221496d74a7d58c0ab38f0f,r103 1 0x22155340e87358c0af58f0f,r103 1 0x2216131aad2858c0b378f10,r103 1 0x2216d663b4da58c0b798f10,r103 1 0x22179d1ac7b458c0bbb8f10,r103 1 0x2122bb6b25d558c0e0d8f11,r103 1 0x21236504860558c0e0d8f11,r103 1 0x21240f1b922958c0e0d8f11,r103 1 0x2124b9b0f2ba58c0e0d8f12,r103 1 0x212564c53f3558c0e0d8f12,r103 1 0x21261058ff8158c0e0d8f12,r103 1 0x2126bc6cad3758c0e0d8f13,r103 1 0x21276900b4ca58c0e0d8f13,r103 1 0x21281615769258c0e0d8f13,r103 1 0x2129327a9aff58c0e4f8f14,r103 1 0x212a52bd932458c0e918f14,r103 1 0x212b76dad62358c0ed38f14]
def last12F : List (List Window) := [r103 1 0x7801,r103 1 0x7802,r103 1 0x7802,r103 1 0x7802,r103 1 0x7803,r103 1 0x7803,r103 1 0x7803,r103 1 0x7804,r103 1 0x7804,r103 1 0x7804,r103 1 0x7805,r103 1 0x7805,r103 1 0x7805,r103 1 0x7806,r103 1 0x7806,r103 1 0x7806,r103 1 0x7807,r103 1 0x7807,r103 1 0x7807,r103 1 0x7808,r103 1 0x7808,r103 1 0x7808,r103 1 0x7809,r103 1 0x7809,r103 1 0x7809,r103 1 0x780a,r103 1 0x780a,r103 1 0x780a,r103 1 0x208743b9c39f4a60759780b,r103 1 0x20879756324d4a6079b780b,r103 1 0x2207ecc13f964a607dd780b,r103 1 0x208843fe08fd4a6081f780c,r103 1 0x20889d0f38564a60861780c,r103 1 0x2088f7f70a794a608a3780c,r103 1 0x208954b755a14a608e5780d,r103 1 0x2089b3518f6c4a60927780d,r103 1 0x208a13c6d28e4a60969780d,r103 1 0x208a7617e4314a609ab780e,r103 1 0x208ada4538f54a609ed780e,r103 1 0x208b404ef9b44a60a2f780e,r103 1 0x208ba83507eb4a60a71780f,r103 1 0x208c11f701dd4a60ab3780f,r103 1 0x208c7d9446744a60af5780f,r103 1 0x208ceb0bf8dc4a60b377810,r103 1 0x208d5a5d03de4a60b797810,r103 1 0x208dcb861d014a60bbb7810]
theorem last12OK : Taxed last12 143 60 := Quick.taxTest.sound (M:=last12H) (N:=last12F) (by decide +kernel)
end Aster71.Tests
namespace Aster71.Biv


theorem twin_7_25 : Contact.TwinPlan 25 7 16520000000000000 145 61 :=
  twinTest.sound (xs:=[
    ⟨4827839,1531,887,1377,9,146,2,1,7095,623262817600⟩,
    ⟨5706368,1805,865,1479,5,135,1,1,19099,1145631318543⟩]) (by decide +kernel)

theorem twin_12_8 : Contact.TwinPlan 8 12 28320000000000000 151 63 :=
  twinTest.sound (xs:=[
    ⟨1847866,1318,500,1080,10,163,6,32,4143,2960289773976⟩,
    ⟨2239743,1549,588,1270,10,157,4,1,526,195085824042⟩,
    ⟨2532825,1549,588,1270,9,167,4,1,590,205112269034⟩,
    ⟨2812027,1549,588,1270,8,157,3,1,923,222765677105⟩,
    ⟨3219912,1496,613,1227,7,166,3,1,1126,241792347834⟩,
    ⟨3566480,1496,613,1227,6,147,2,1,2003,274909578398⟩]) (by decide +kernel)

theorem twin_12_9 : Contact.TwinPlan 9 12 28320000000000000 151 63 :=
  twinTest.sound (xs:=[
    ⟨2007378,1522,577,1189,6,134,2,1,1838,218262874631⟩,
    ⟨2331217,1469,601,1205,9,146,3,1,868,194962623352⟩,
    ⟨2722820,1469,601,1205,8,155,3,1,941,207109505314⟩,
    ⟨3159269,1469,601,1205,7,165,3,1,1028,222094823712⟩,
    ⟨3676924,1207,530,989,5,171,3,1,630,124315596690⟩,
    ⟨3744804,1522,577,1187,3,153,2,1,2176,270868930174⟩]) (by decide +kernel)

theorem twin_12_10 : Contact.TwinPlan 10 12 28320000000000000 151 63 :=
  twinTest.sound (xs:=[
    ⟨2143907,1496,567,1227,10,164,5,1,348,163786683425⟩,
    ⟨2448713,1496,567,1227,9,166,4,1,471,175081237232⟩,
    ⟨2727333,1496,567,1226,8,159,3,4,2937,762271764220⟩,
    ⟨3103893,1442,590,1183,7,165,3,1,927,204593275995⟩,
    ⟨3413302,1442,590,1183,6,146,2,1,1692,233100803516⟩,
    ⟨3923128,1332,638,1093,5,149,2,1,2112,252371502646⟩]) (by decide +kernel)

theorem twin_12_11 : Contact.TwinPlan 11 12 28320000000000000 151 63 :=
  twinTest.sound (xs:=[
    ⟨2388874,1451,559,1160,6,135,2,1,1569,193298365929⟩,
    ⟨2691046,1470,557,1206,8,156,3,1,681,175799870935⟩,
    ⟨3019829,1417,580,1162,7,162,3,1,871,188472576499⟩,
    ⟨3381970,1204,493,986,5,146,2,1,810,112356988375⟩,
    ⟨4101452,1052,557,863,4,154,2,1,1044,123781389000⟩]) (by decide +kernel)


end Aster71.Biv

end
section
set_option linter.all false
set_option Elab.async false
section BevelChordProof
/-! Pass a chord to a split divisor of degree exactly equal to the gap. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

open Koala73.Slices Koala73.Slices.Orbit

variable {B V : Polynomial K} {F : Decoders} {w₀ : K}

theorem exact_trace105 [IsAlgClosed k] (ρ : K →+* k)
    (h : Chord fam.r fam.g fam.labels B V F a w₀)
    (lo : a+1≤B.natDegree) (hi : B.natDegree≤a+1007) :
    ∃ D : Polynomial k,D.natDegree=B.natDegree-a ∧ Trace ρ fam D (axis ρ F V w₀) := by
  have ht : B.natDegree-a ≤ (B.map ρ).natDegree := by
    rw [Polynomial.natDegree_map]
    exact Nat.sub_le ..
  obtain ⟨D,hD,he⟩ := split_factor ht
  refine ⟨D,he,by omega,by omega,?_,?_,?_,?_⟩
  · intro z hz
    exact (h.degree z hz).trans (by omega)
  · intro i
    apply IsCoprime.of_isCoprime_of_dvd_left _ hD
    apply IsCoprime.symm
    refine (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
    intro hx
    have hv : (B.map ρ).eval (grid ρ i)=0 := Polynomial.dvd_iff_isRoot.mp hx
    rw [grid,Polynomial.eval_map_apply] at hv
    exact (h.sites i) (ρ.injective (hv.trans (map_zero ρ).symm))
  · have ha := (Polynomial.isCoprime_map ρ).mpr (h.clean w₀ h.anchor)
    rw [h.affine w₀,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ha
    exact IsCoprime.of_isCoprime_of_dvd_left
      (((Polynomial.isCoprime_map ρ).mpr h.slope).mul_right ha) hD
  · intro z hz
    have ht := (Polynomial.map_dvd_map' ρ).mpr (h.residue z hz)
    rw [h.affine z,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_sub ρ,
      Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ht
    unfold Axis.residue Axis.factorAt axis
    dsimp only
    apply hD.trans
    convert dvd_neg.mpr ht using 1
    rw [map_sub]
    ring

end Aster71.Swell
end
end BevelChordProof
end

section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK

def InnerBelow (m : ℕ) : Prop :=
  ∃ (fam : Family) (D : Polynomial baseK) (S : Banner.Axis baseK)
    (R H : Form baseK), D.natDegree ≤ m ∧ Swell.Trace embedK fam D S ∧
    Source embedK fam R extK ∧ Fits fam 132078 ∧
    First fam (sitesK fam) R H ∧ ShortPick fam (sitesK fam) R H ∧
    5 ≤ Raw.index H ∧ Raw.index H ≤ 12 ∧ wideGarden H.totalDegree (Raw.index H)

private theorem taxBox7_small {e v : ℕ} (h : possible taxBox7 e v) :
    graphI e v (taxBox7.price v) true :=
  of_decide_eq_true (limits_sound
    (by decide +kernel : limits taxBox7 (fun e v => decide (graphI e v (taxBox7.price v) true)) = true) h)

private theorem reject_boostedBox {k E : Type} [Field k] [Field E]
    [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
    {ρ : K →+* k} {f : Family} {R H : Form k}
    (src : Source ρ f R E) (fit : Fits f 132078)
    (rich : Rich f (fieldJet E ρ f) R H (primary.price (Raw.index H)))
    (hb : boostedBox H.totalDegree (Raw.index H)) : False := by
  have inlet : Inlet ρ f R E := ⟨src.seed, fit, src.table⟩
  obtain ⟨q⟩ := src.table
  rcases hb with ⟨hu7, hb25⟩ | ⟨hu12, hlo8, hhi11⟩
  · have hrich66 : Rich f (fieldJet E ρ f) R H 66000000000000000 := by
      refine ⟨rich.toAtom, rich.full, lt_of_not_ge fun hn₀ => ?_⟩
      have htw : TwinPlan H.totalDegree (Raw.index H) (primary.price (Raw.index H)) 145 61 := by
        rw [hu7, hb25]; exact Biv.twin_7_25
      obtain ⟨F, hF, hbF, huF⟩ := htw.seed src rich fit
      have hnF := right_ne_zero_of_mul hF.ne
      have hx : (H*F).totalDegree ≤ 145 + H.totalDegree := by
        rw [MvPolynomial.totalDegree_mul_of_isDomain rich.prime.ne_zero hnF, add_comm]
        exact Nat.add_le_add_right hbF _
      have hy : Raw.index (H*F) ≤ 61 + Raw.index H := by
        rw [index_mul rich.prime.ne_zero hnF, add_comm]
        exact Nat.add_le_add_right huF _
      have h' : Rich f (fieldJet E ρ f) (H*F) H (primary.price (Raw.index H)) :=
        ⟨⟨rich.prime, dvd_mul_right .., rich.positive⟩, rich.full, rich.large⟩
      have hre : boxTry7.r ≤ H.totalDegree := by rw [hb25]; decide
      have hte : boxTry7.t ≤ Raw.index H := by rw [hu7]; decide
      have hah : Ahead H.totalDegree (Raw.index H) (primary.price (Raw.index H)) boxTry7.z := by
        rw [hu7, hb25]; decide +kernel
      have hbd : 66000000000000000 + 256 + boxTry7.price 61 < target := by decide +kernel
      obtain ⟨G, hG⟩ := hF.retry_cap (W:=boxTry7) q.toSetup h'.divides hy
        (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 256) _) hbd)
      obtain ⟨hg, hk⟩ := hG.focus q hF PassboxTry7.valid (h'.reserve q.toSetup hre hte hah.sound)
      by_cases hgr0 : graphI G.totalDegree (Raw.index G) (boxTry7.price (Raw.index G)) true
      · exact hg.reject q hF (graph_sound hgr0)
      have hposG := hg.possible hF hk
      have hsmall := box_small_7 hposG
      have hG_info : (Raw.index G = 3 ∧ 10 ≤ G.totalDegree ∧ G.totalDegree ≤ 14) ∨
          (Raw.index G = 4 ∧ 5 ≤ G.totalDegree ∧ G.totalDegree ≤ 10) ∨
          (Raw.index G = 5 ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ 5 ∧
            graphI G.totalDegree 5 35300000000000000 true) := by
        rcases hsmall with hgr | ⟨hv4, he14⟩ | h5
        · exact (hgr0 hgr).elim
        · have hv3 := hg.full.low
          have hpos_lim := hposG.2.2.2
          have hpos_lo := hposG.2.2.1
          generalize G.totalDegree = e at hgr0 hv4 he14 hpos_lim hpos_lo ⊢
          generalize Raw.index G = v at hgr0 hv4 hv3 hpos_lim hpos_lo ⊢
          interval_cases v
          · have : 1 ≤ e := by omega
            by_contra! hc
            have : e ≤ 9 := by omega
            interval_cases e <;> exact hgr0 (by decide +kernel)
          · have hlim4 : boxTry7.limit 4 = 10 := by decide +kernel
            rw [hlim4] at hpos_lim
            have : 2 ≤ e := by omega
            by_contra! hc
            have : e ≤ 4 := by omega
            interval_cases e <;> exact hgr0 (by decide +kernel)
        · exact Or.inr (Or.inr h5)
      have hG_card : (hits f (fieldJet E ρ f) G).card ≤ 50931284117875200 := by
        rcases hG_info with ⟨hv, _, he⟩ | ⟨hv, _, he⟩ | ⟨hv, _, _, hgr5⟩
        · have h1 := Inlet.early_bound40 ⟨hF, fit, src.table⟩ hg (by omega) (by omega)
          rw [hv] at h1; exact h1.trans (by decide +kernel)
        · have h1 := Inlet.early_bound40 ⟨hF, fit, src.table⟩ hg (by omega) (by omega)
          rw [hv] at h1; exact h1.trans (by decide +kernel)
        · have h1 := hg.graph q hF (graph_sound (by rwa [hv])) (fun _ => rfl)
          exact h1.trans (by decide +kernel)
      have hd1 : taxBox7.r ≤ H.totalDegree + G.totalDegree := by
        rcases hG_info with ⟨_, hl, _⟩ | ⟨_, hl, _⟩ | ⟨_, hl, _, _⟩ <;> rw [hb25] <;> change 27 ≤ _ <;> omega
      have hd2 : taxBox7.t ≤ Raw.index H + Raw.index G := by
        rcases hG_info with ⟨hv, _, _⟩ | ⟨hv, _, _⟩ | ⟨hv, _, _, _⟩ <;> rw [hu7, hv] <;> decide
      have hf1 : Ahead H.totalDegree (Raw.index H) (primary.price (Raw.index H)) taxBox7.z := by
        rw [hu7, hb25]; decide +kernel
      have hf2 : Ahead G.totalDegree (Raw.index G) (boxTry7.price (Raw.index G)) taxBox7.z := by
        rcases hG_info with ⟨hv, hl, hr⟩ | ⟨hv, hl, hr⟩ | ⟨hv, hl, hr, _⟩ <;>
          (rw [hv]; generalize G.totalDegree = e at hl hr ⊢; interval_cases e <;> decide +kernel)
      have hp : Reserve f (fieldJet E ρ f) (H*F) (H*G) taxBox7 :=
        hG.reserve q.toSetup h' hg hd1 hd2 hf1.sound hf2.sound
      have hu' : Raw.index (H*F) ≤ 61 - Raw.index G + Raw.index (H*G) := by
        rw [index_mul rich.prime.ne_zero hg.prime.ne_zero]
        have : Raw.index G ≤ 5 := by rcases hG_info with ⟨hv,_,_⟩|⟨hv,_,_⟩|⟨hv,_,_,_⟩ <;> omega
        omega
      have hc : (hits f (fieldJet E ρ f) (H*G)).card + 256 + taxBox7.price (61 - Raw.index G) < target := by
        rw [hits, locus_mul]
        have hsum := (Finset.card_union_le (hits f (fieldJet E ρ f) H) (hits f (fieldJet E ρ f) G)).trans
          (Nat.add_le_add hn₀ hG_card)
        unfold hits at hsum
        have hpr : taxBox7.price (61 - Raw.index G) ≤ 87000000000000000 := by
          rcases hG_info with ⟨hv,_,_⟩|⟨hv,_,_⟩|⟨hv,_,_,_⟩ <;> rw [hv] <;> decide +kernel
        unfold target; omega
      obtain ⟨Q, hQ⟩ := hF.retry_cap (W:=taxBox7) q.toSetup hG.joint hu' hc
      obtain ⟨hq, hq'⟩ := hQ.focus_tax q hF taxBox7Valid (by decide) (by decide)
        (by
          rw [limitA, if_neg (by decide : ¬143 = 0),
              MvPolynomial.totalDegree_mul_of_isDomain rich.prime.ne_zero hg.prime.ne_zero]
          have : 2 ≤ G.totalDegree := by rcases hG_info with ⟨_,hl,_⟩|⟨_,hl,_⟩|⟨_,hl,_,_⟩ <;> omega
          omega)
        (by
          rw [limitU, if_neg (by decide : ¬58 = 0), index_mul rich.prime.ne_zero hg.prime.ne_zero]
          have : 3 ≤ Raw.index G := hg.full.low
          omega)
        hp
      exact hq.reject q hF (graph_sound (taxBox7_small (hq.possible hF hq')))
    exact inlet.grid_reject hrich66 (by rw [hu7, hb25]; exact Biv.box7_25_hi) le_rfl fit
  · have hrich145 : Rich f (fieldJet E ρ f) R H 145000000000000000 := by
      refine ⟨rich.toAtom, rich.full, lt_of_not_ge fun hn₀ => ?_⟩
      have htw : TwinPlan H.totalDegree (Raw.index H) (primary.price (Raw.index H)) 151 63 := by
        rw [hu12]
        generalize H.totalDegree = b at hlo8 hhi11 ⊢
        interval_cases b
        · exact Biv.twin_12_8
        · exact Biv.twin_12_9
        · exact Biv.twin_12_10
        · exact Biv.twin_12_11
      obtain ⟨F, hF, hbF, huF⟩ := htw.seed src rich fit
      have hnF := right_ne_zero_of_mul hF.ne
      have hx : (H*F).totalDegree ≤ 151 + H.totalDegree := by
        rw [MvPolynomial.totalDegree_mul_of_isDomain rich.prime.ne_zero hnF, add_comm]
        exact Nat.add_le_add_right hbF _
      have hy : Raw.index (H*F) ≤ 63 + Raw.index H := by
        rw [index_mul rich.prime.ne_zero hnF, add_comm]
        exact Nat.add_le_add_right huF _
      have h' : Rich f (fieldJet E ρ f) (H*F) H (primary.price (Raw.index H)) :=
        ⟨⟨rich.prime, dvd_mul_right .., rich.positive⟩, rich.full, rich.large⟩
      have hre : boxTry12.r ≤ H.totalDegree := by change 8 ≤ _; omega
      have hte : boxTry12.t ≤ Raw.index H := by rw [hu12]; decide
      have hah : Ahead H.totalDegree (Raw.index H) (primary.price (Raw.index H)) boxTry12.z := by
        rw [hu12]; generalize H.totalDegree = b at hlo8 hhi11 ⊢; interval_cases b <;> decide +kernel
      have hbd : 145000000000000000 + 256 + boxTry12.price 63 < target := by decide +kernel
      obtain ⟨G, hG⟩ := hF.retry_cap (W:=boxTry12) q.toSetup h'.divides hy
        (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 256) _) hbd)
      obtain ⟨hg, hk⟩ := hG.focus_rate q hF boxTry12OK hx hy (h'.reserve q.toSetup hre hte hah.sound)
      by_cases hgr : graphI G.totalDegree (Raw.index G) (boxTry12.price (Raw.index G)) true
      · exact hg.reject q hF (graph_sound hgr)
      obtain ⟨he8,hv3⟩ : G.totalDegree = 8 ∧ Raw.index G = 3 := by
        have h := hg.possible hF hk
        have hh := of_decide_eq_true (limits_sound (W:=boxTry12)
          (by decide +kernel : limits boxTry12 (fun b u => decide
            (graphI b u (boxTry12.price u) true ∨ b = 8 ∧ u = 3)) = true) h)
        exact hh.resolve_left hgr
      have hG_card := hg.graph q hF (graph_sound (show
          graphI G.totalDegree (Raw.index G) 5600000000000000 true by rw [he8,hv3];decide +kernel)) (fun _ => rfl)
      have hd1 : last12.r ≤ H.totalDegree + G.totalDegree := by rw [he8]; change 16 ≤ _; omega
      have hd2 : last12.t ≤ Raw.index H + Raw.index G := by rw [hu12,hv3]; decide
      have hf1 : Ahead H.totalDegree (Raw.index H) (primary.price (Raw.index H)) last12.z := by
        rw [hu12]; generalize H.totalDegree = b at hlo8 hhi11 ⊢; interval_cases b <;> decide +kernel
      have hf2 : Ahead G.totalDegree (Raw.index G) (boxTry12.price (Raw.index G)) last12.z := by
        rw [he8,hv3]; decide +kernel
      have hp : Reserve f (fieldJet E ρ f) (H*F) (H*G) last12 :=
        hG.reserve q.toSetup h' hg hd1 hd2 hf1.sound hf2.sound
      have hu' : Raw.index (H*F) ≤ 60 + Raw.index (H*G) := by
        rw [index_mul rich.prime.ne_zero hg.prime.ne_zero,hv3]
        omega
      have hc : (hits f (fieldJet E ρ f) (H*G)).card + 256 + last12.price 60 < target := by
        rw [hits, locus_mul]
        have hsum := (Finset.card_union_le (hits f (fieldJet E ρ f) H) (hits f (fieldJet E ρ f) G)).trans
          (Nat.add_le_add hn₀ hG_card)
        exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hsum 256) _) (by decide +kernel)
      obtain ⟨Q,hQ⟩ := hF.retry_cap (W:=last12) q.toSetup hG.joint hu' hc
      obtain ⟨hq,hq'⟩ := hQ.focus_tax q hF last12OK (by decide) (by decide)
        (by
          rw [limitA, ite_eq_right (by decide : ¬143 = 0),
              MvPolynomial.totalDegree_mul_of_isDomain rich.prime.ne_zero hg.prime.ne_zero,he8]
          omega)
        (by simpa only [limitU,ite_eq_right (by decide : ¬60 = 0)] using hu') hp
      have hlt := of_decide_eq_true (limits_sound
        (by decide +kernel : limits last12 (fun e v => decide (graphI e v (last12.price v) true)) = true)
        (hq.possible hF hq'))
      exact hq.reject q hF (graph_sound hlt)
    have hcert : GridCertificate 132078 H.totalDegree (Raw.index H) 145000000000000000 := by
      rw [hu12]
      generalize H.totalDegree = b at hlo8 hhi11 ⊢
      interval_cases b
      · exact Biv.box12_8_hi
      · exact Biv.box12_9_hi
      · exact Biv.box12_10_hi
      · exact Biv.box12_11_hi
    exact inlet.grid_reject hrich145 hcert le_rfl fit

theorem lowBelow {m : ℕ} (hm₀ : m ≤ 1007) (move : LightTransfer embedK extK)
    (inside : ¬ InnerBelow m) :
    GoalPacket7101.ExcludeAt 250220000000000000 1 m := by
  intro r g t B V F a w h hn hm lo hi
  have hd : 131071+B.natDegree-a≤132078 := by omega
  let fam : Family := ⟨r,g,t,by rw [← hn];decide,hm,fun {_} hz =>
    (h.degree _ hz).trans (hd.trans (by decide)),h.inj⟩
  let k := AlgebraicClosure K
  let ρ := algebraMap K k
  let E := FractionRing (Polynomial k)
  let _ : CharP k 2130706433 := charP_of_injective_ringHom ρ.injective 2130706433
  let _ : CharP E 2130706433 :=
    charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial k) E)
    (IsFractionRing.injective ..)
  obtain ⟨D,hD,τ⟩ := Swell.exact_trace105 (fam:=fam) ρ h lo (by omega)
  have hs : Fits fam 132078 := fun z hz => (h.degree z hz).trans hd
  obtain ⟨R,src,hit⟩ := entryPoint (E:=E) ρ fam hs hn.symm τ move
  let f := fam
  have fit := hs
  have τ' := τ
  have inlet : Inlet ρ f R E := ⟨src.seed,fit,src.table⟩
  obtain ⟨q⟩ := src.table
  obtain ⟨H,rich,cap,high,pick⟩ := src.seed.start_max q hit
  rcases routes cap high with hg|hg|hg|hg
  · have hlo : 5 ≤ Raw.index H := by
      by_cases h5 : 5 ≤ Raw.index H
      · exact h5
      exfalso
      have hdegH : H.totalDegree ≤ 17 := by unfold garden at hg; omega
      have h5' := Inlet.beyond_four src fit rich pick (fun {S₀ Q} hS₀ hQ h5Q h12Q hlimQ => by
        have safeQ := of_decide_eq_true (limits_sound entryGuard (hQ.possible (W:=broad) hS₀ hlimQ))
        have hQR : Excess f (fieldJet E ρ f) R 1 Q primary :=
          (show Excess f (fieldJet E ρ f) S₀ 1 Q primary from
            ⟨hQ.toAtom, by simpa using hQ.divides, by rw [sites_one]; exact hQ.large⟩).return_to
            src.seed (one_dvd _) q.toSetup hQ safeQ
        exact hQ.large.not_ge (pick.1 Q hQR.toAtom ⟨h12Q, hlimQ⟩ (by unfold priority; omega))) hg
      omega
    have hh : First f (fieldJet E ρ f) R H := ⟨rich,cap,fun h => False.elim (by omega)⟩
    exact inside ⟨f,D,_,R,H,by omega,τ',src,fit,hh,pick,hlo,high,reduce_pairs hg hlo⟩
  · exact rich.reject q src.seed (graph_sound hg)
  · exact inlet.grid_reject rich hg le_rfl fit
  · exact reject_boostedBox src fit rich hg

def PrimeExclusion : Prop :=
  ∀ {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK} {R G : Form baseK},
    Swell.Trace embedK f D S → Inlet embedK f R extK → PrimeCase f (sitesK f) R G → False

abbrev Transfer := LightTransfer embedK extK

def PrimeBelow (m : ℕ) : Prop :=
  ∀ {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK} {R G : Form baseK},
    D.natDegree ≤ m → Swell.Trace embedK f D S → Inlet embedK f R extK →
      PrimeCase f (sitesK f) R G → False

theorem lowerBelow {m : ℕ} (hm₀ : m ≤ 1007) (move : Transfer) (close : PrimeBelow m) :
    GoalPacket7101.ExcludeAt 250220000000000000 1 m := by
  apply lowBelow hm₀ move
  rintro ⟨f,D,S,R,H,hd,τ,src,fit,first,pick,lo,hi,hg⟩
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  obtain ⟨G,hh⟩ := settle src fit τ first pick hg
  have g : Inlet embedK f R extK := ⟨src.seed,fit,src.table⟩
  exact close hd τ g hh

theorem lower (move : Transfer) (close : PrimeExclusion) :
    GoalPacket7101.ExcludeAt 250220000000000000 1 1007 :=
  lowerBelow le_rfl move (fun _ τ g hh => close τ g hh)

end Peak7114Low
end
