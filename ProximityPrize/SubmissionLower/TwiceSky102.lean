-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky101
import ProximityPrize.SubmissionLower.TwiceSky096
set_option linter.all false
set_option Elab.async false

namespace Twice
/- IrisVerticalSweep -/
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical
open scoped Classical
variable {D N F Q J : R} {G : Root F}
variable {i j k m n s u A B d w : ℕ}
def verticalLimits (x y a b d w A B j τ : ℕ) :=
  widths x y a b (d-j+(x-1)*(τ-j)) (w-2*j+(y-1)*(τ-j))
    (A+a*(τ-j)) (B+b*(τ-j))
theorem Law.vertical_sweep (p : Law F J N D G) (h : Dims Q d w A B) (hn : ¬F ∣ Q)
    (hsmall : w / 2 < p7000)
    (hj : (vertical F Q).rootMultiplicity G = j) (hu : s ≤ u)
    (hm : s*(i+j)+u*(m-1) < n) :
    ∃ f : MvPolynomial (Fin 3) Ω, f ≠ 0 ∧
      (∀ l, degreeOf l f ≤ verticalLimits (planeX F) (planeY F) (planeA F) (planeB F) d w A B j (vertical F Q).natDegree l) ∧
      ∀ z, Regular F J D z → WOrd (loadWeights u s) z (F^i*Q) n →
        f ∈ thick (basePoint z) m := by
  let _ : Fact (Irreducible (plane F)) := ⟨p.irred⟩
  have hv : vertical F Q ≠ 0 := fun h => hn (vertical_dvd p.prime p.free p.balance.positive h)
  have hd : degreeOf 2 Q ≤ d := MvPolynomial.degreeOf_le_iff.mpr fun e he => by
    have := (h e he).1
    omega
  have hk : (vertical F Q).natDegree ≤ min (w/2) d :=
    Polynomial.natDegree_map_le.trans ((unpack_degree 2 Q).trans (le_min h.bound hd))
  obtain ⟨q,hq,he,hq'⟩ := normal_coeff hv (le_refl _) hj
  have hr := p.balance.cap h hq (by omega) (by omega)
    (show q.natDegree ≤ j + ((vertical F Q).natDegree-j) by omega)
  have hc := sweep_bound p.irred.ne_zero (plane_degree p.free) p.balance.ordered (plane_cap p.free) hr
  obtain ⟨f,hf,hd,ho⟩ := hc.eliminate (sweep_ne _ p.irred
    (mul_ne_zero (pow_ne_zero _ p.bottom_ne) he))
  refine ⟨f,hf,hd,?_⟩
  intro z hz hl
  exact ho _ _ (sweep_order p.irred.ne_zero (plane_cap p.free) hr
    (p.visit hz h.bound hq (by omega) (factorial_ne (by omega))
      (hz.order p.prime.ne_zero hu hl hm _) _))
end Iris71.Geo.Radial
end
end

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisBook1080 -/
section
namespace Iris71.Geo.Radial
open Iris71.Certificate
def book1080 : Book := ⟨685, fun i => ⟨
    Iris71.Certificate.entry 5 0x84210842108421084210841ce739ce739ce739ce739ce7318c6318c6318c6318c6318c6314a5294a5294a5294a5294a5294aa5294a5294a5294a5294a4a5294a5294a5294a5294a5084210842108421084210839ce739ce739ce739ce739ce6318c6318c6318c6318c6318c6294a42118c6318c6316b5ad6b5ad6b5294a5294a5294a4a5294a5294a5294a5294a529421084210842108421084210739ce739ce739ce739ce739ce7318c6318c6318c6318c6318c6314a52108420c6318c63739ce739ce6b5ad6b5ad6b18c6318c6318b5ad6b5ad6b5ad6a5294a5294a529494a5294a5294a5284210842108421084210841ce739ce739ce739ce739ce739cc6318c6318c6318c6318c6318c6318a5294a5294a5294a5294a5294a5294a5294a5294a529484210842108421084210842108421084210842108421084242108420f7bdef7b9ce739cd6b5ad6b5ac6318c6318c62d6b5ad6b5ad6a5294a5294a525294a5294a5294a108421084210841ce739ce739ce739ce739ce739ce6318c6318c6318c6318c6318c6318c6318c6318c6294a5294a5294a5294a5294a5294a5294a5294a5210842108421084 i,
    Iris71.Certificate.entry 3 0x5b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6c92492492492492492492492492492492492492492492492492492492492492492492492491b6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492449249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249 i,
    Iris71.Certificate.entry 7 0x51a3468d1a254a952a54a81020408103468d1a3468d12a54a952a540810204081a3468d1a3468952a54a952a54081020408103468d1a3468d1a254a952a54a95020408102040d1a3468d1a254a952a540810204081a3468d1a344a952a54a95020408102068d1a3468d12a54a952a540810204081a3468d1a3468952a54a952a0408102040d1a3468d1a344a952a54a952a040810204081020408102068d1a34408102068d1a3468810204081a3468d1a3440810204081a3468d1a3468952a54a952a040810204081a3468d1a344a952a54a95020408102040d1a3468d1a344a952a54a952a040810204081a3468d1a3468952a54a952a5408102040810204081020408102040810204081a3468d10204081a3468d1a20408103468d1a34408102040d1a3468d1a20408102040d1a3468d1a20408102040d1a3468d1020408102040d1a3468d1a254a952a54a81020408103468d1a3468d12a54a952a54a81020408102068d1a3468d1a344a952a54a952a54081020408102068d1a3468d1a3468d1a344a952a54a952a54a952a540810204081020408102068d1a3468d1a3468d1a3468952a54a952a54a952a54a9502040810204081020408103468d102040d1a34408103468d102040d1a34688102040d1a3468d1020408103468d1a34408102040d1a3468d1020408103468d1a346881020408103468d1a346881020408103468d1a3468d1a3468d10204081020408102040d1a3468d1a3468d1a3468d1a3468810204081020408102040810204081a3468d1a3468d1a3468d1a3468d10204081020408102040810204081a3468d1a3440810204081 i,
    Iris71.Certificate.entry 14 0x2af8abe2af8abe2af8abe0050014005001400500140014005001400500140052af8abe2af8abe2af8abe2af8014005001400500140050005001400500140050014abe2af8abe2af8abe2af8abe00500140050014005001400500050014005001400500140052af8abe2af8abe2af8abe2af8abe00500140050014005001400500050014005001400500140052af8abe2af8abe2af8abe005001400500140050005001400500140050014abe2af8abe2af8abe2af8014005001400500140050005001400500140050014abe2af8abe2af8abe2af8014005001400500140050005001400500140050014abe2af8abe2af8abe2af8abe0050014005001400500140014005001400500140052af8abe2af8abe2af8abe2af80140050014005001400500140014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af801400500140050abe2af8abe2af8abe005001400500140050abe2af8abe2af8abe2af8014005001400500140050abe2af8abe2af8abe2af8abe0050014005001400500140014005001400500140050014abe2af8abe2af8abe2af80140050014005001400500050014005001400500140052af8abe2af8abe2af8abe2af80140050014005001400500140014005001400500140050014abe2af8abe2af8abe2af8abe00500140050014005001400500050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050abe2af8abe2af8abe005001400500142af8abe2af8abe2af8014005001400500142af8abe2af8abe2af8abe0050014005001400500142af8abe2af8abe2af8abe0050014005001400500142af8abe2af8abe2af80140050014005001400500142af8abe2af8abe2af8abe0050014005001400500140014005001400500140052af8abe2af8abe2af8abe2af80140050014005001400500140014005001400500140050014abe2af8abe2af8abe2af8abe2af801400500140050014005001400500050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8014005001400500140050014005001400500140050005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe00500140050014005001400500140050014005001400500050014005001400500140050014005001400500140052af8abe2af801400500142af8abe2af801400500142af8abe2af801400500142af8abe2af8abe005001400500142af8abe2af8abe2af8014005001400500142af8abe2af8abe2af8014005001400500142af8abe2af8abe2af8014005001400500142af8abe2af8abe2af8abe0050014005001400500142af8abe2af8abe2af8abe0050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe005001400500140050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8014005001400500140050 i,
    Iris71.Certificate.entry 8 0x150c07040201150c07040201150c0704020118150c07040201180c07040201180c0704020120120c0704020120180c0704020120180c07040201251c120c0704020125150c0704020125150c0704020118100804020115090402011812080402011c150a0402011c180a0402011c150a04020120100804020120100804020120120904020125201008040201251008040201251008040201322010080402013220100804020132201008040201b838019f33011508030115080301200e060201200e06020125200c05020125200c0502012b2010080402012b1508040201322510080402013a180a0502013a180a0402013a2b12080402014332180a050201432b150a050201432b150a0502014d2b15090402014d32180a0502014d2b15090402015f2f01b680532b01af8a6d584227011908030119080301211b07030121070301271807030127180703012d1e0b0402012d1e0b040201502c13080301502c1308030150190b0301502c130804020159200e05020159200e05020159200e06020189431c0c05020189431c0c05020189431c0c0502019e772510080402019e772510080402019e772510080402019e673a20150e0a07050302019e894325150e0a07050302019e673a20150e0a07050302019e894d2b1c120c0806040302019e673a20150e0a0705040302019e593220150e0a0705040302011906011906011e06011e060127060127060133120501331205014b230d04014b230d0401501d0b0401501d0b04015c270b04015c270b040199561b08030199561b080301ab3d18070301ab3d18070301ab6e482d1e140d08040201ab6e482d1e140d080402019e674d3a2b2018120e0a0806040302019e89594332251c15100c090705040302019e89674d3a2b20150e0a0806040302019e775943322518100c090705040302019e67321506019e6732150601 i,
    Iris71.Certificate.entry 11 0x7d002802c03003003f400a00b00c00c00fd002802c03003003f400b81401601801801fa005c05806006007e801701601801801fa007c0880b00c00c00fd003e05c05806006007e801f02e02c03003003f401201b02202c03003003f401201401601801801fa00900a00b00c00c00fd002e03c03803003f400a008006007e801702201c01801fa006c0a009006007e801b02e02401801fa006c0a009006007e801f01e01c01801fa007c07807006007e801f02202001801fa00900f80f00e00c00fd004803c03803003f401200f00e00c00fd006207c07807006007e803103e03c03803003f401881f01e01c01801fa02dc1bfd013c0cbe801400e00be801400e00be801f01a01400fd003e03402801fa00900f80b008007e802403e02c02001fa00a80f80f00e00c00fd005405003803003f401882401e01c01801fa00e40b809008007e803902e02401801fa00e41501100e00c00fd00840c40b809008007e804205405004804003f402102a02802402001fa01301501401000c00fd00980c40b809008007e804c05405004003003f402f02efa02d43f852055f40570890d815c20826fa006003802fa006003802fa00800d006005f4010006005f401301700c00be802602e018017d005807405003003f401601d01400c00fd009e0ac09007005f402782b02401c017d009e06005002fa013c1581200e00c00fd00b007c06804003f402c01f01a01000fd00b007c06805003f404404203602c02001fa02202101b01601000fd01101080d80b008007e809d0ec09007807006007e809d0ec09007807006007e809d0ec09007807006007e809d0cc0e40f81401a02403004004007e809d1101081201401a02403004004007e809d0cc0e40f81401a02403004004007e809d1101301501b02202c0380500600800fd013a1981c81f0280340480600800c01001fa02742c03103e0500680900c01001802003f400c005fa006002fd003a017e801d00bf4013005fa009802fd0064044027d0064044027d009408806003fa01281100c007f402781c01400fe804f03802801fd00b609805003fa016c1300a007f404c05503401c017d01301540d007005f405503c02e018017d01540f00b806005f405506d08e0b00e81301801c01801fa02a8368470580740980c00e00c00fd013a1982603905407c0b81101a0240380500600800fd013a2202c0420620900d81401e02c0400600800c01001fa0274440660980e41501f0280340480700a00c01001fa02743b0580840c41201701e02c0400600800c01001fa027433031028017e809d0cc0c40a005 i,
    Iris71.Certificate.entry 35 0x5d8139b0047c9071a483b57ec28ffe9a8eca035d0b7b3eaa4bfb77604e6c01123117ba201a2d6244031931a48207f902cfaa92fcddd8139b0043cd3e4427fa585fe100d6e22d9fd7153de3eaa4bf377604e6c014ef76abf1fb9e672d3ca05515c7be17f0dcf6e97df11da3c8c07bb02736007ce0ea35cf462fce39e77bcb1e3c710648a768f233a6ec09cd801f525f53b3ccfe055e7a2fce824f5aca6d79da3c8ce8bb02736008853bbf14e8d385729cf3737a4389fbac6e74bc06ee4e3f6f06cdd8139b004808ed7d6757945e70e29add979c90ee9fc389fbc7c86fc9ae716ec09cd80235e87ec639a50edba711e50200e4449f559ccc9d2f137e4d738b7604e6c012a680e4f9f3a0ddfe37326fd926c960ed7cdc509ca41b2eb3b2734821ce8b7604e6c00ea8012bd9a914fd053654e894e6a454e550daad0c1a9a410e72abb027360073aa9416cd4519acc9b09af9e135146df7c6c89d856cd20873955d8139b004efeec49c80ed4486500ac5bc99fb84d9ab3e82394777604e6c0102ffc588a072882cf3f709b2de7d04727feec09cd802856062a33f613f82a7ece79eb8fd6df3e09f411c9ffbb0273600a1dadb1b0f29249cf1df9c12e23bf386d86763efe012ec09cd80282a3670b3da0a9cb677e704ab8efce1b471d8fbf7d0bb027360095428fe24efe191e91df05c7dd3be0bddf8763efdf3eec09cd801f084964b39545c95c70ecdf6bce1d9c8fd9bde62418bb027360070ecc01d8e1d9a5959cf83bbc138767239c6f7988fb2ec09cd801cd83c48d3865f75a473cc40534e197fd6b1bde623ecbb0273600943124074d60cdd431ac60893f35c52a16669f2bbbd4d16828615d8139b003659e2b6c69f2adb54d3e56e9e9a7caeed1345a0a13d7604e6c00da3f9aa91a759cd3734eb3de986c48f1d5cd168284f5d8139b0046cdd0cfe65d42978ccbb6b731996b0f4d5317c495ca61ee9f44eec09cd802366e866231914b00462f88342cc80e26eb98ddc25e030f74f9ed7604e6c011b37433118dacf41e31707ae8c63d39e638c61e79d5987ba7cf6bb0273600ea0c6b10c8caf56ff5d8139b0065098ed3240e8367b2ec09cd801fa3a3f314017628227e67cd656ec09cd801fea5c7e33fb3af1167ef3c92beec09cd801f689c16a3ce81ac1c7794765c4ebddb0f65d8139b003d029bcf8786998438eede384d9d7bb61c3bb0273600aa6f8194ce4ff00f29c2691e77384d273726f2963c0eec09cd80283e2700339d6651c873bff72b4e57db9db9bca58ff4bb0273600937606434d737164d9ab22299c34d01169069a026b80d6ca184add8139b00391c3590c6c666594cd34045949a6809ac13431f788b7604e6c0146f2d8759ae65f73a35254ab806c4e85978d30846ef1a18fbc45bb027360073c592894ca6715af98a97daa9322d25a74619e7a2c6ec09cd801ce49fe8431fae77ca6421734d8c6dbbbe518679e897bb0273600a7c3c3e70cadb6d3418f426aa33220be61a638a9073cc33cf44b5d8139b00672b828465dd9df910ba230e8916eaf3f602e9afd17e5ad9052caec09cd801f05a5d022e050df085d2bb26f4b7579fa5177b316382fe511fb57604e6c00f82d2e81170dcca972ec09186a5b9922778bbfd781a980ee6a05bb027360071af3a36cab098bf915d8dd6d62b4b1168454b1ab888a82720985d8139b0053b49373c54b18238cae087b6b152c694fe2ba41df7e54139047aec09cd801c6bce8db2a51c676c561ba5d24ac5cae1c9528ea6002a09c823d7604e6c00f0717bbb8edd5376fbb0273600e77d9812944daae829a37f2fa11b2004f377604e6c01bd136b312bcddd8e245104168e6f73dd444a75670ba8c42b17b9bb02736007e3bf6f5cfc7815909f1909de1bb02736007e122c204fc2479679f1909dc8bb0273600b35c873c8ee83a1f31dd0783903acf594f57604e6c00fa4e8e369dc72fbda3acf594c97604e6c0122b55c441c11e9c9f3823dbffc6ed93e03eec09cd8022eb19ced3813979bc70274099cddb27bfd5d8139b0047e2372b6694d794bcd29b17149a5364a043409e50037604e6c011f88dca49a4c6b9473498df55e6931c6724d02793f75d8139b0054a082b1062534de6cc62c7fde9910d8ce030d947f9f7604e6c0152820abb988f0b5d2314bc07626459b019cc538e2e85d8139b003705d2ffa5b592e2d0bcaad789971d280d8bb02736007d3be344cb68d533516d1aee052da363f3e5b46c9facb511bf8fdd8139b00392349212548607010a8be19209517c560429e1b57737604e6c00e9b9fbaf954b1b53a2a2f86468545f157dca786d5d65d8139b003ab20c844547ff7accac85e77a951452afb29e1b57597604e6c00f1024b5093bb6702b27b4aedba4ff3b270c9ac9d9f5933f7d876bb0273600788125a849ac9689393ad81fba2811eb78c4dc7e84fc99fbec365d8139b003c4092d424d5b918bc9d2e70501356f27e226ade67764cfdf61b2ec09cd802fef1ab2d388f7c6a247f7e5ddc9086a28c1246680ae23356230446388156aec09cd802fef1ab2d387ce87b4473d3d85490c3e8d0923d145692335622f2463881546ec09cd802fef1ab2d3881f5336471ea82c491169cd6124a3090a23332882e463881546ec09cd8014226fd54212f502c62db906cc84cbb658588e44d5d2117abc1b4201c7b2a83b97ded48796e01880e6974b3a1cb065102ec09cd8019664564d25022d5e43139312084e6b4f5508dc70d7e11737b646204db1b083c1a4b2707b4452100e6974b2a1cb0650e6ec09cd8013e49ba09217af90a62e55238544df2a47b08dea37ba11903b6c020528669c3c415c1287b4fbfca0e6974b2a1cb0650e6ec09cd8015d52e08c231f1985a3066fa1e44d5b6c0508898a3cb0fddd812a1ce1812b0372da8b98705c03ff0d57d9f1a1af1f11483684b12f5d8139b0021eae6b80384ef4f0c53d3b9b288cab979f0f99b455e2019fb650396b5cc1070c051990d975540c1b8d896e4381850ab86945d9dfbb02736004fd0eabe465f412dd0a1aadebb117b3a5d21f666c674402d73f80732dfc770e09990201b4323b60374a343d0708aef580d34bc61f7604e6c00fbd2cf131f05005e3bb02736007dbfd725cf82802ee5d8139b003b779cb84754e8ba0eec09cd801db2952a43aa745cf97604e6c00e18b36f39ba245c02bb02736007001f1ee8dd122dfe5d8139b003696b967268faf7194cf87447add8139b003696b966668df5b33ccf874477dd8139b0038191f5a66200be030c4019e64983f8ba61bb027360070323eb4cc3d3a4a6987a789b5307f174b97604e6c00e99c61eb96c1a59152d835275e5a38b8f7eec09cd801d19c11132d7a2e57c5af468170b47171ed5d8139b0036004b90e540c73394a818fcf814dcd137bbb02736006c009721ca7fdad4814ffbaa3a29b9a26ef7604e6c0154200f751343fc87f27b8a06884d1256ef8995ba0d4dd8139b00550803dd44d070a7589db9f77813425bca22656e834b7604e6c00ef2455b9118602aac230c117f435e98a6546b8981245d8139b003bc5784d04613db7c08caf15c08d799206d22f42de637604e6c0093eba32e8d17d06d81351d921a1fc0045b439036e8a088d615090fdc86d8a1d1e4fd94395d5281057d3e669bb0273600491a167d4675f4b9689983f59e0fe0022da1c5b1379c445083c387ee436c50e8dff1221caf8d3a42be9f334dd8139b001a2a02f0228f8bd4b8442cb260877e79f550c9c36f3e175918cf82c175c7a05693b2390b2a8b26e13af9abf42732c74284d4df141093bae04c125e7bdd824b80cb25d8139b00181012f802ec5f23644a4437a007d1360700d8396b6a17b85547c2dd3a722056186e780b0ff1ec01428d482027599ef504ec882050991e83041327bd7d8236dd6ea0471f316ebb02736002abc4a03c59c6b176891f3654e0f33bcb701a8b0a9e82e159b2c85e6659c10c3e937cc187ff6a5431f38c20061d437930c91480c01776b90c8301d380f86260b5debb02736002640972c0506ab6b0884176e440dec410ca17e039b202f8b47e08604e56a30c21c2e8c18acab74432192d2006481136b0c406cb68193924a3030edef59065198e57bb02736002aa6575105616e51f0a86bc7940adfd78b4056fec872ec09cd800a9f378c8156bbfda62a1af1e4c2b7f5e2d015bfb21c i⟩⟩
end Iris71.Geo.Radial
end

/- AtlasVoteLater71 -/
section
set_option maxHeartbeats 54000000
set_option maxRecDepth 46000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
open Iris71.Dual.Data
def select1080 : ℕ → ℕ := Iris71.Certificate.entry 8 0x70734655553b706846555b3b7068465b5b3b706f6346555b3b70464655553b705b465b5b3b67684646445b5b6769464655553b674946435b5b3b62646346465b5b3b62474246465b3b623c4246435b3b70714655553b70465b553b7072465b5b3b6e6c4644553b6e6d4655553b6e6446435b3b67634644553b673c465b553b673c435b5b3b6249464655553b62464646553b624643435b3b5f49464655553b5f49424655553b5f494643465b3b165d3b16573b7044555570465b5b626346553b6246465b3b62664644553b624f465b5b3b6149464644555b613c4646553b5f4f46465b5b3b5e474644553b5e474655553b5e4f46465b5b3b5c573c4644553b5c4f464646555b5c4f4646435b5b56494646554d3b564f424646553b5649424646543b504f3b164b4a493b16403f3e3d3c3b67444d3b6743513b626b444d3b626a513b6265444d3b6249434c3b60494244553b604942435b3b564f42465555564f42465b5b563c425a58564f424343593b533c42444d3b534846464d3b53524246513b4e3d4646464d3b4e3d4246464d3b4e3d4246434c3b163f484646464541163f474646464441163f47464646434116393634321d1d1d18191717163a3735331d1d1d1919171716383634321d311d19191717162b2825221f1d1c1919181818162a2724211d1e1b1a1919191716292623201d1d1b191919191767443b67433b62443b62433b62463b62463b5f3c443b5f3c433b564942443b564942433b564742443b564742433b504942443b504942433b164a3b46443b164a3b46433b163c42423b3b163c42423b4116302e25221f1d1b171717162f2d2c23211d1b171717161412100e0c0a070707050504030201161513110f0d0b09080806050503030000807f7d7b797776767676767676767676807e7c7a787676767676767676767676858384828186858383828186
theorem outside1080 : Outside catalog1080 404 27 117 116 = true := by decide +kernel
theorem verified1080 : book1080.certified catalog1080 404 27 select1080 = true := by decide +kernel
end Iris71.Geo.Radial
end
end

/- AtlasVoteResult71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
variable {lo hi : ℕ}
theorem Book.voting {e : ℕ} {idx : ℕ → ℕ} (v : b.Valid lo hi) (hd : 0 < d)
    (hc : b.certified C n d idx = true) (ho : Outside C n d j e = true) :
    Voting C (↑n/d) lo hi := by
  intro P F H g s t Γ h N pk hl hh hs on₀ p ig light hy hx ha hk ha' hk' hn hN hn₀ quart tiny
  by_cases he : 19 ≤ planeX F+2*planeY F ∨ 6 ≤ planeY F
  · exact exterior_vote ho hd he p.xy hN hy ha hk
  have h₀ : firstColumn (planeY F) ≤ planeX F := by
    unfold firstColumn
    split
    · exact hx (by assumption)
    exact p.xy
  have ht : Site (planeX F) (planeY F) (planeA F) (planeB F) :=
    ⟨h₀,by omega,hy,by omega,ha,ha',hk,hk'⟩
  obtain ⟨i,hi,j,hj,hu,hv,hcls⟩ := Book.gather hc hd ht
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hu
  have hz := v i hi pk hl hh hs on₀ p ig light h₁ h₂ h₃ h₄ h₅ h₆ hn hN hn₀ quart tiny
  exact ⟨j,hj,hv.relax (by positivity) hcls (by rw [h₁,h₂]) h₃ h₅ hz (Or.inr (.inl (by rw [h₁,h₂])))⟩
theorem first_vote (v : book880.Valid 980 1514) : FirstVote := by
  unfold FirstVote
  rw [show E₁ = ((16745:ℕ):ℚ)/↑(1000:ℕ) by norm_num [E₁]]
  exact Book.voting v (by decide) verified880 outside880
theorem second_vote (v : book1080.Valid 1515 5433) : SecondVote := by
  unfold SecondVote
  rw [show E₂ = ((404:ℕ):ℚ)/↑(27:ℕ) by norm_num [E₂]]
  exact Book.voting v (by decide) verified1080 outside1080
end Iris71.Geo.Radial
end
end

/- IrisRadialSpace -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
structure Tray where
  x : ℕ
  y : ℕ
  a : ℕ
  b : ℕ
  A : ℕ
  B : ℕ
def tray (F : R) (A B : ℕ) : Tray :=
  ⟨planeX F,planeY F,planeA F,planeB F,A,B⟩
abbrev Vector5 := Fin 5 →₀ ℕ
def allowed (q : Tray) (i j : ℕ) (e : Vector5) : Prop :=
  e 0 + e 1 + e 2 + q.x*i + j ≤ 88021 ∧
  e 1 + 2*e 2 + q.y*i + 2*j ≤ 28892 ∧
  e 3 + q.a*i < q.a*q.A ∧ e 4 + q.b*i < q.b*q.B
def bin (q : Tray) (i j : ℕ) : System :=
  restrictSupport Ω {e | allowed q i j e}
variable {q : Tray} {e : Vector5}
theorem mem_bin : Q ∈ bin q i j ↔ ∀ e ∈ Q.support, allowed q i j e := by
  rw [bin,mem_restrictSupport_iff]
  exact ⟨fun h e he => h he,fun h _ he => h _ he⟩
instance bin_finite (q : Tray) (i j : ℕ) : Module.Finite Ω (bin q i j) := by
  have := (box_good slots Ω 88021 28892 ![q.a*q.A,q.b*q.B]).2
  apply Submodule.finiteDimensional_of_le (S₂:=boxSpace slots Ω 88021 28892 ![q.a*q.A,q.b*q.B])
  intro Q hQ
  rw [boxSpace,mem_restrictSupport_iff]
  intro e he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_bin.mp hQ _ he
  refine ⟨show e 0 + e 1 + e 2 ≤ 88021 by omega,show e 1 + 2*e 2 ≤ 28892 by omega,?_⟩
  intro k;fin_cases k
  · exact (Nat.le_add_right (e 3) _).trans h₃.le
  exact (Nat.le_add_right (e 4) _).trans h₄.le
theorem mem_bin_weight (hn : Q ≠ 0) :
    Q ∈ bin q i j ↔ wt (jetF slots) Q + q.x*i + j ≤ 88021 ∧
      wt (idxF slots) Q + q.y*i + 2*j ≤ 28892 ∧
      degreeOf 3 Q + q.a*i < q.a*q.A ∧ degreeOf 4 Q + q.b*i < q.b*q.B := by
  rw [mem_bin]
  constructor
  · intro h
    have he := support_nonempty.mpr hn
    obtain ⟨u,hu,eu⟩ := exists_mem_eq_sup _ he (jetF slots)
    obtain ⟨v,hv,ev⟩ := exists_mem_eq_sup _ he (idxF slots)
    obtain ⟨s,hs,es⟩ := exists_mem_eq_sup _ he (fun e : Vector5 => e 3)
    obtain ⟨t,ht,et⟩ := exists_mem_eq_sup _ he (fun e : Vector5 => e 4)
    rw [wt,eu,wt,ev,degreeOf_eq_sup,es,degreeOf_eq_sup,et]
    exact ⟨(h u hu).1,(h v hv).2.1,(h s hs).2.2.1,(h t ht).2.2.2⟩
  rintro ⟨hx,hy,ha,hb⟩ e he
  exact ⟨le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=jetF slots) he) _) _) hx,
    le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=idxF slots) he) _) _) hy,
    lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 3 he) _) ha,
    lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 4 he) _) hb⟩
theorem mul_bin (p : PlaneLaw P F d) :
    F*Q ∈ bin (tray F A B) i j ↔ Q ∈ bin (tray F A B) (i+1) j := by
  by_cases h : Q = 0
  · simp [h]
  rw [mem_bin_weight (mul_ne_zero p.prime.ne_zero h),mem_bin_weight h,wt,wt,
    sup_weight_mul_field _ (jetF_add slots) p.prime.ne_zero h,
    sup_weight_mul_field _ (idxF_add slots) p.prime.ne_zero h,
    degreeOf_mul_eq p.prime.ne_zero h,degreeOf_mul_eq p.prime.ne_zero h]
  simp only [tray,planeX,planeA,planeB,wt,Nat.mul_succ]
  have hi := p.index
  unfold wt at hi
  omega
end Iris71.Geo.Radial
end
end

/- IrisRadialSplit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def fringe (q : Tray) (i j : ℕ) : System :=
  bin q i 0 ⊓ restrictSupport Ω {e | e 2 < j}
def times (Q : R) (U : System) : System := U.map (LinearMap.mulLeft Ω Q)
instance fringe_finite (q : Tray) (i j : ℕ) : Module.Finite Ω (fringe q i j) :=
  Submodule.finiteDimensional_of_le (show fringe q i j ≤ bin q i 0 from inf_le_left)
instance times_finite (Q : R) (U : System) [Module.Finite Ω U] : Module.Finite Ω (times Q U) :=
  inferInstanceAs (Module.Finite Ω (U.map (LinearMap.mulLeft Ω Q)))
theorem rank_times (h : Q ≠ 0) (U : System) : finrank Ω (times Q U) = finrank Ω U :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft Ω Q)
    (fun _ _ he => mul_left_cancel₀ h he) U).finrank_eq.symm
theorem low_degree (hn : Q ≠ 0) (h : Q ∈ fringe q i j) : degreeOf 2 Q < j := by
  rw [degreeOf_eq_sup]
  obtain ⟨u,hu,eu⟩ := exists_mem_eq_sup _ (support_nonempty.mpr hn) (fun e : Vector5 => e 2)
  rw [eu]
  exact (mem_restrictSupport_iff Ω).mp h.2 hu
theorem cut_disjoint (q : Tray) (i j : ℕ) (U : System) :
    fringe q i j ⊓ times (MvPolynomial.X 2 ^ j) U = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨h,Q,hQ,rfl⟩
  by_cases hn : MvPolynomial.X 2 ^ j * Q = 0
  · exact hn
  have he := low_degree hn h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    degreeOf_pow_eq _ _ _ (X_ne_zero _), degreeOf_X,ite_eq_left rfl,mul_one] at he
  omega
theorem allowed_step :
    allowed q i 0 (e + Finsupp.single 2 j) ↔ allowed q i j e := by
  simp [allowed]
  omega
theorem mono_bin (h : allowed q i j e) (c : Ω) : monomial e c ∈ bin q i j := by
  intro d hd
  have := support_monomial_subset hd
  rwa [mem_singleton.mp this]
theorem split_jet (q : Tray) (i j : ℕ) :
    fringe q i j ⊔ times (MvPolynomial.X 2 ^ j) (bin q i j) = bin q i 0 := by
  apply le_antisymm
  · refine sup_le inf_le_left ?_
    rintro _ ⟨Q,hQ,rfl⟩
    rw [LinearMap.mulLeft_apply,as_sum Q,Finset.mul_sum]
    apply Submodule.sum_mem
    intro e he
    rw [mul_comm,← monomial_add_single]
    exact mono_bin (allowed_step.mpr (mem_bin.mp hQ e he)) _
  intro Q hQ
  rw [as_sum Q]
  apply Submodule.sum_mem
  intro e he
  have ha := mem_bin.mp hQ e he
  by_cases hl : e 2 < j
  · refine Submodule.mem_sup_left ⟨mono_bin ha _,(mem_restrictSupport_iff Ω).mpr ?_⟩
    intro d hd
    rwa [mem_singleton.mp (support_monomial_subset hd)]
  apply Submodule.mem_sup_right
  let e' := e - Finsupp.single 2 j
  have hd : e' + Finsupp.single 2 j = e := tsub_add_cancel_of_le
    (Finsupp.single_le_iff.mpr (le_of_not_gt hl))
  have h' : allowed q i j e' := allowed_step.mp (by rwa [hd])
  refine ⟨_,mono_bin h' (Q.coeff e),?_⟩
  rw [LinearMap.mulLeft_apply,mul_comm,← monomial_add_single,hd]
end Iris71.Geo.Radial
end
end

/- IrisRadialRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def successive (U : System) (F : R) (i : ℕ) := U.comap (LinearMap.mulLeft Ω (F^i))
theorem success_zero (U : System) (F : R) : successive U F 0 = U := by
  ext x;change F^0*x ∈ U ↔ x ∈ U;simp
theorem success_step :
    Q ∈ successive U F (i+1) ↔ F*Q ∈ successive U F i := by
  change F^(i+1)*Q ∈ U ↔ F^i*(F*Q) ∈ U
  rw [pow_succ,mul_assoc]
theorem success_le (p : PlaneLaw P F d) (hu : U ≤ bin (tray F A B) 0 0) (i : ℕ) :
    successive U F i ≤ bin (tray F A B) i 0 := by
  induction i with
  | zero => rwa [success_zero]
  | succ i ih => exact fun _ h => (mul_bin p).mp (ih (success_step.mp h))
theorem Law.root_le (p : Law F J N D G) (h : ¬F ∣ Q) :
    (vertical F Q).rootMultiplicity G ≤ degreeOf 2 Q := by
  let _ : Fact (Irreducible (plane F)) := ⟨p.irred⟩
  have hn : vertical F Q ≠ 0 := fun he => h (vertical_dvd p.prime p.free p.balance.positive he)
  obtain ⟨q,_,_,hl⟩ := normal_coeff (v:=G) hn
    (Polynomial.natDegree_map_le.trans (unpack_degree 2 Q)) rfl
  exact (Nat.le_add_right _ _).trans hl
theorem Law.root_degree (p : Law F J N D G) (h : ¬F ∣ Q) :
    (vertical F Q).rootMultiplicity G ≤ (vertical F Q).natDegree := by
  let _ : Fact (Irreducible (plane F)) := ⟨p.irred⟩
  have hn : vertical F Q ≠ 0 := fun he => h (vertical_dvd p.prime p.free p.balance.positive he)
  obtain ⟨q,_,_,hl⟩ := normal_coeff (v:=G) hn (le_refl _) rfl
  exact (Nat.le_add_right _ _).trans hl

/- The low-degree fringe is taken modulo F. It suffices to control the degree
of the image in the vertical polynomial ring, before evaluating at the root. -/
theorem Law.success_inter (p : Law F J N D G) (V : System)
    (hj : ∀ Q ∈ successive U F i, ¬F ∣ Q → j ≤ (vertical F Q).natDegree) :
    (fringe q i j ⊔ times F V) ⊓ successive U F i ≤ times F (successive U F (i+1)) := by
  rintro Q ⟨h,hq⟩
  suffices F ∣ Q by
    obtain ⟨Q,rfl⟩ := this
    exact ⟨Q,success_step.mpr hq,rfl⟩
  by_contra hn
  obtain ⟨L,hl,_,⟨Q',_,rfl⟩,he⟩ := Submodule.mem_sup.mp h
  change L + F*Q' = Q at he
  have hd : ¬F ∣ L := fun h => hn (he ▸ dvd_add h (dvd_mul_right ..))
  have hv : vertical F F = 0 := by
    have hr : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    rw [vertical_free F p.free,hr,map_zero]
  have ht := hj Q hq hn
  rw [← he,map_add,map_mul,hv,zero_mul,add_zero] at ht
  exact (low_degree (show L ≠ 0 by rintro rfl;exact hd (dvd_zero _)) hl).not_ge (ht.trans (Polynomial.natDegree_map_le.trans (unpack_degree 2 L)))
theorem Law.success_rank (p : Law F J N D G) (l : PlaneLaw P F d)
    (hu : U ≤ bin (tray F A B) 0 0)
    (hj : ∀ Q ∈ successive U F i, ¬F ∣ Q → j ≤ (vertical F Q).natDegree) :
    finrank Ω (successive U F i) + finrank Ω (bin (tray F A B) (i+1) j) ≤
      finrank Ω (successive U F (i+1)) + finrank Ω (bin (tray F A B) i j) := by
  let q := tray F A B
  let V := times (MvPolynomial.X 2 ^ j) (bin q (i+1) j)
  let T := fringe q i j ⊔ times F V
  let L := bin q i 0
  have hi := success_le l hu i
  have hu₀ := Submodule.finiteDimensional_of_le hi
  have hu₁ := Submodule.finiteDimensional_of_le (success_le l hu (i+1))
  have h₀ : times F V ≤ times (MvPolynomial.X 2 ^ j) (bin q i j) := by
    rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
    exact ⟨F*Q,(mul_bin l).mpr hQ,mul_left_comm ..⟩
  have h₁ : T ⊔ successive U F i ≤ L := sup_le
    ((sup_le_sup_left h₀ _).trans_eq (split_jet q i j)) hi
  have h₂ := Submodule.finrank_mono h₁
  have h₃ := Submodule.finrank_mono (p.success_inter (q:=q) V hj)
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq T (successive U F i)
  have h₅ := Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j) (times F V)
  have h₆ := Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j)
    (times (MvPolynomial.X 2 ^ j) (bin q i j))
  have h₇ := le_antisymm ((inf_le_inf_left (fringe q i j) h₀).trans_eq
    (cut_disjoint _ _ _ _)) bot_le
  rw [h₇,finrank_bot,add_zero,rank_times p.prime.ne_zero] at h₅
  have hw : (MvPolynomial.X 2 : R)^j ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  rw [cut_disjoint,finrank_bot,add_zero,split_jet,rank_times hw] at h₆
  rw [rank_times p.prime.ne_zero] at h₃
  dsimp only [T,V,L,q] at *
  rw [rank_times hw] at h₅
  omega
end Iris71.Geo.Radial
end
end

/- IrisRadialEnvelope -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit

def knee134 : ℚ := 13661/100000
def weight134 (h : ℕ) : ℚ := (9920+h)/((134/1000)*p7000:ℚ)
def NarrowValue : Prop :=
  ∀ {g : Decoders} {w : K} {t Γ : Finset K} {h d e m : ℕ}
    {f : MvPolynomial (Fin 2) Ω},
  Packet g w t h → 980 ≤ h → h ≤ 5433 → Γ ⊆ t →
  0 < m → weight134 h*d ≤ (1/2:ℚ)*m → f ≠ 0 → degreeOf 0 f ≤ e → degreeOf 1 f ≤ d →
  (∀ z ∈ Γ, f ∈ thick ![point g w z 3,point g w z 0] m) →
  (Γ.card:ℚ)*m^2 ≤ cost (max knee134 (weight134 h*d/m))*d*e + (e+(d:ℚ))*m
structure Tangent where
  μ : ℚ
  α : ℚ
  β : ℚ
  L : ℚ
  c : ℚ
  t : ℚ
  e : ℚ
structure Fits (r : Tangent) (q : Tray) (h : ℕ) : Prop where
  a : 0 < q.a
  b : 0 < q.b
  A : 0 < q.A
  B : 0 < q.B
  first : q.a*(q.y*q.A+28892+(2*q.y-1)*14446) < p7000
  second : q.b*q.B < p7000
  Lpos : 0 < r.L
  Lbound : (9920+h:ℚ) ≤ r.L*((129/1000)*p7000) ∨
    ((9920+h:ℚ) ≤ r.L*((134/1000)*p7000) ∧ r.L ≤ r.α ∧
      10000001 ≤ 4000000*(r.μ*r.β-1)*(r.α+r.L))
  ebound : (47294+h:ℚ) ≤ r.e*(3*h)
  α : 0 ≤ r.α
  β : 0 < r.β
  c : 0 ≤ r.c
  t : 0 ≤ r.t
  leading : 1 ≤ r.μ*r.β
  square : r.c-2*(r.μ*r.β-1)*r.t ≤ (r.μ*r.L-1/(p7000:ℚ))*r.β+r.α-8001/1000
  linear : (r.μ*r.β-1)*r.t^2-2*r.c*r.t ≤ 8001/1000*r.α-4*r.L
  base : r.c*r.t^2 ≤ 4*r.L*r.α
  disc : 89 ≤ 40*(r.μ*r.β-1)*(r.α+r.L)
  pole : r.β/p7000 ≤ r.α+r.L
def envelope (r : Tangent) (q : Tray) (i j τ : ℕ) : ℚ :=
  let x : ℚ := q.x
  let y : ℚ := q.y
  let k := (τ:ℚ)-j
  let d := y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*k
  let v := y*q.B+28892+1-2*y*i-2*j+(2*y-1)*k
  i+(j:ℚ)+r.e*((r.L+r.α)*d+r.β*v)
def OrderPrice : Prop :=
  ∀ {g : Decoders} {s : K} {t Γ : Finset K} {h n i A B d : ℕ}
    {P : Ideal R} {F Q : R} {G : Root F} {H : Raw} {r : Tangent},
    Packet g s t h → 980 ≤ h → h ≤ 5433 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    Fits r (tray F A B) h →
    (∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z)) →
    r.μ*p7000*planeB F < (Γ.card:ℚ) →
    Q ∈ successive (layers g s t h (planeA F*A) (planeB F*B) n) F i →
    ¬F ∣ Q → (n+1:ℚ) ≤ (3*h:ℚ)*envelope r (tray F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree)
def BadPrice : Prop :=
  ∀ {g : Decoders} {s : K} {t Γ : Finset K} {h d : ℕ}
    {P : Ideal R} {F : R} {G : Root F} {H : Raw} {L : ℚ},
    Packet g s t h → 980 ≤ h → h ≤ 5433 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    TwoLight P → On g s P Γ → (∀ z ∈ Γ, ¬Regular F (jetH H) (botH H) (point g s z)) →
    6*planeY F*planeA F < p7000 → (9920+h:ℚ) ≤ L*((129/1000)*p7000) →
    L*badDegree (planeX F) (planeY F) < 1 →
    let m : ℚ := badDegree (planeX F) (planeY F)
    let k : ℚ := badHeight (planeY F) (planeA F) (planeB F)
    (Γ.card:ℚ) ≤ (cost (L*m)*m+1)*k + m
end Iris71.Geo.Radial
end
end

/- AtlasRadCurve71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
theorem cost_eq {u : ℚ} (hu : u < 1) :
    cost u * (1-u)^2 = max (89/10*(1-u)^2) (4 + 4001/1000*(1-u)) := by
  have hx := sub_pos.mpr hu
  rw [cost,max_mul_of_nonneg _ _ (sq_nonneg _)]
  congr 1
  field_simp
  <;> ring
theorem cost_pos (hu : u < 1) : 0 < cost u := by
  exact lt_of_lt_of_le (by norm_num : (0:ℚ) < 89/10) (le_max_left _ _)
theorem cost_lower (hu : 0 ≤ u) (hl : u < 1) : 89/10 ≤ cost u :=
  le_max_left _ _
theorem cost_curve (hu : u < 1) :
    4+4001/1000*(1-u) ≤ cost u*(1-u)^2 := by
  rw [cost_eq hu]
  exact le_max_right _ _
theorem cost_legacy (hn : 0 ≤ u) (hu : u < 1) :
    cost u*(1-u)^2 ≤ 4+5*(1-u) := by
  rw [cost_eq hu]
  apply max_le
  · nlinarith only [mul_nonneg hn (sub_nonneg.mpr hu.le),hn]
  · linarith only [hu]
structure Band (u c : ℚ) : Prop where
  lower : 0 ≤ u
  upper : u < 1
  openL : u < c
  base : 2/3 ≤ c
  peak : c < 1
  ratio : (1-c)*cost u = 2
  slope : (1-c)*(2+2*(u/(1-u))) ≤ c
theorem band (hu : 0 ≤ u) (hl : u < 1) : ∃ c, Band u c := by
  have hp := cost_pos hl
  have hq := cost_lower hu hl
  have ht := sub_pos.mpr hl
  let c := 1-2/cost u
  have hr : (1-c)*cost u = 2 := by
    unfold c
    rw [sub_sub_cancel,div_mul_cancel₀ _ hp.ne']
  have ha : 2/3 ≤ c := by nlinarith
  have hb : c < 1 := by nlinarith
  have hh : (1-c)*2 ≤ c*(1-u) := by
    have hk := cost_curve hl
    have hs : 2*(1-u)^2+4*(1-u) ≤ cost u*(1-u)^2 := by
      nlinarith only [hk,hu,hl,mul_nonneg hu ht.le]
    apply le_of_mul_le_mul_right _ (mul_pos hp ht)
    linarith only [hs,congrArg (fun z : ℚ => z*(1-u)) hr,
      congrArg (fun z : ℚ => z*(1-u)^2) hr]
  refine ⟨c,hu,hl,?_,ha,hb,hr,?_⟩
  · nlinarith
  apply le_of_mul_le_mul_right _ ht
  rw [mul_assoc,add_mul,mul_assoc,div_mul_cancel₀ _ ht.ne']
  linarith only [hh]
theorem Band.pos (h₀ : Band u c) : 0 < c := by linarith only [h₀.base]
theorem Band.under (h₀ : Band u c) (hr : 1 ≤ r) (hi : c*r < 1) : u*r < 1 :=
  (mul_lt_mul_of_pos_right h₀.openL (by linarith : 0 < r)).trans hi
theorem Band.progression (h₀ : Band u c) (hr : 1 ≤ r) (hi : c*r < 1) :
    (1-c*r) * cost (u*r) + 2*r*(r-1) ≤ 2 := by
  have hp : 0 < r := by linarith
  have he : 0 < 1-u := sub_pos.mpr h₀.upper
  have hm := h₀.under hr hi
  have hy : 0 ≤ r-1 := sub_nonneg.mpr hr
  have hd : 0 ≤ 1-2*(r-1) := by linarith only [mul_le_mul_of_nonneg_right h₀.base hp.le,hi]
  let t := (u/(1-u))*(r-1)
  have ht : 0 ≤ t := mul_nonneg (div_nonneg h₀.lower he.le) hy
  have ht₁ : (1-t)*(1-u) = 1-u*r := by
    unfold t
    field_simp
    <;> ring
  have hx : 1-c*r ≤ (1-2*(r-1))*(1-c)*(1-t)^2 := by
    have hq : 1-c*r ≤ (1-2*(r-1))*(1-c)*(1-2*t) := by
      have h' := mul_le_mul_of_nonneg_right h₀.slope hy
      have hk := mul_nonneg (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hy) ht
      unfold t at hk ⊢
      linarith only [h',hk]
    exact hq.trans (mul_le_mul_of_nonneg_left (by nlinarith)
      (mul_nonneg hd (sub_nonneg.mpr h₀.peak.le)))
  have hh : (1-t)^2 * cost (u*r) ≤ cost u := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos he)
    rw [mul_right_comm,← mul_pow,ht₁,mul_comm,cost_eq hm,cost_eq h₀.upper]
    have hz : 1-u*r ≤ 1-u := by linarith only [mul_nonneg h₀.lower hy]
    exact max_le_max (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hm.le) hz 2)
      (by norm_num)) (by linarith only [hz])
  have hl := mul_le_mul_of_nonneg_right hx (cost_pos hm).le
  rw [mul_assoc ((1-2*(r-1))*(1-c))] at hl
  have hk := hl.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hd (sub_nonneg.mpr h₀.peak.le)))
  rw [mul_assoc,h₀.ratio] at hk
  nlinarith
theorem Band.power (h₀ : Band u c) (hb : 0 < b) (hk : a ≤ b) (hl : c*b < a)
    (hv : v*a ≤ u*b) :
    v < 1 ∧ a*(a-c*b)*cost v + 2*b*(b-a) ≤ 2*a^2 := by
  have ha : 0 < a := (mul_pos h₀.pos hb).trans hl
  have he : 1 ≤ b/a := (one_le_div ha).mpr hk
  have hc : c*(b/a) < 1 := by
    rw [← mul_div_assoc,div_lt_one ha]
    exact hl
  have hm : v ≤ u*(b/a) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ ha).mpr hv
  have hh := h₀.under he hc
  have hq := h₀.progression he hc
  have hv' := mul_le_mul_of_nonneg_left (cost_mono hm hh) (sub_nonneg.mpr hc.le)
  refine ⟨hm.trans_lt hh,?_⟩
  have hx := (add_le_add_left hv' _).trans hq
  field_simp at hx
  linarith only [hx]
end Iris71.Geo.Radial
end
end

/- AtlasRayCubic71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
variable {x y v : ℚ}
theorem Fits.flat_bound (p : Fits r q h) (hy : 0 ≤ y) (hx : 0 < x)
    (he : (r.μ*x-y/p7000)*x ≤ (89/10*y+x)*v) :
    x ≤ (r.L+r.α)*y+r.β*v := by
  have ha := add_pos_of_pos_of_nonneg p.Lpos p.α
  have hd : 89/10 ≤ 4*(r.μ*r.β-1)*(r.L+r.α) := by
    linarith only [p.disc]
  have hb : 89/10*x*y ≤ (r.μ*r.β-1)*x^2 + 89/10*(r.L+r.α)*y^2 := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
  have hq := mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
  have he' := mul_le_mul_of_nonneg_right he p.β.le
  apply le_of_mul_le_mul_left _ (show 0 < 89/10*y+x by positivity)
  simp only [div_eq_mul_inv] at hq he' hb ⊢
  linarith only [hb,hq,he']
theorem Fits.flat_balanced (p : Fits r q h)
    (hp : 10000001 ≤ 4000000*(r.μ*r.β-1)*(r.α+r.L)) (hy : 0 ≤ y) (hx : 0 < x)
    (he : (r.μ*x-y/p7000)*x ≤ (10000001/1000000*y+x)*v) :
    x ≤ (r.L+r.α)*y+r.β*v := by
  have ha := add_pos_of_pos_of_nonneg p.Lpos p.α
  have hd : 10000001/1000000 ≤ 4*(r.μ*r.β-1)*(r.L+r.α) := by
    linarith only [hp]
  have hb : 10000001/1000000*x*y ≤ (r.μ*r.β-1)*x^2 + 10000001/1000000*(r.L+r.α)*y^2 := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
  have hq := mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
  have he' := mul_le_mul_of_nonneg_right he p.β.le
  apply le_of_mul_le_mul_left _ (show 0 < 10000001/1000000*y+x by positivity)
  simp only [div_eq_mul_inv] at hq he' hb ⊢
  linarith only [hb,hq,he']
theorem Fits.cubic (p : Fits r q h) (hy : 0 ≤ y) (hx : 0 < x) :
    0 ≤ (r.μ*(x+r.L*y)-y/p7000)*x^2*r.β -
      ((8001/1000*x+4*r.L*y)*y+x^2)*(x-r.α*y) := by
  have ha : 0 ≤ ((r.μ*r.β-1)*x + r.c*y)*(x-r.t*y)^2 :=
    mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr p.leading) hx.le)
      (mul_nonneg p.c hy)) (sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_right p.square (show 0 ≤ y*x^2 by positivity)
  have hc := mul_le_mul_of_nonneg_right p.linear (show 0 ≤ y^2*x by positivity)
  have hd := mul_le_mul_of_nonneg_right p.base (show 0 ≤ y^3 by positivity)
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [ha,hb,hc,hd]
theorem Fits.ceiling (p : Fits r q h) (hy : 0 ≤ y) (hx : 0 < x)
    (he : (r.μ*(x+r.L*y)-y/p7000)*x^2 ≤ ((8001/1000*x+4*r.L*y)*y+x^2)*v) :
    x ≤ r.α*y + r.β*v := by
  have hu : 0 < (8001/1000*x+4*r.L*y)*y+x^2 := by have := p.Lpos; positivity
  apply le_of_mul_le_mul_left _ hu
  linarith only [p.cubic hy hx,mul_le_mul_of_nonneg_right he p.β.le]
end Iris71.Geo.Radial
end
end

/- AtlasRayBad71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem radius_cap {u : ℚ} (hp : 0 < m)
    (hu : (9920+h:ℚ) ≤ u*((129/1000)*p7000)) :
    radius h d m ≤ u*d/m := by
  have h₀ : 0 < (129/1000:ℚ)*p7000 := by unfold p7000;norm_num
  have h₁ : 0 < (m:ℚ) := by positivity
  rw [radius,div_le_div_iff₀ (mul_pos h₀ h₁) h₁]
  linarith only [mul_le_mul_of_nonneg_right hu
    (show 0 ≤ (d:ℚ)*m by positivity)]
theorem bad_price (v : ValuePrice) : BadPrice := by
  intro g s t Γ h d P F G H u pk hl hh hs p ig l ht on₀ nz ha hu hm
  obtain ⟨f,hf,he,hd,hz⟩ := exception_bound p ig ht l ha
  have hr : radius h (badDegree (planeX F) (planeY F)) 1 ≤
      u * badDegree (planeX F) (planeY F) := by
    simpa using radius_cap (d:=badDegree (planeX F) (planeY F)) (m:=1) (by decide) hu
  have hc := v pk hl hh hs (by decide : 0 < 1) (hr.trans_lt hm) hf he hd
    (fun z he => hz _ (seeds_eq g s z) (on₀ z he F p.mem) (on₀ z he (jetH H) ig.graph.law) (nz z he))
  simp only [Nat.cast_one,one_pow,mul_one] at hc
  dsimp only
  have hk := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_mono hr hm)
      (Nat.cast_nonneg (α:=ℚ) (badDegree (planeX F) (planeY F))))
    (Nat.cast_nonneg (α:=ℚ) (badHeight (planeY F) (planeA F) (planeB F)))
  linarith only [hc,hk]
end Iris71.Geo.Radial
end
end
end Twice
