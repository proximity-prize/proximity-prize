-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky101
import ProximityPrize.SubmissionLower.Sky096
set_option linter.all false

set_option Elab.async false
-- Source module Sky102
section
set_option linter.all false
set_option Elab.async false
/- IrisVerticalSweep -/
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical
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
  rw [show E₁ = ((15803:ℕ):ℚ)/↑(1000:ℕ) by norm_num [E₁]]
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
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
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
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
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
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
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
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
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
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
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
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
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
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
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
end

-- Source module Sky103
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def SupplyPrice7101 : Prop :=
  ∀ {g : Decoders} {w : K} {t : Finset K} {h A B : ℕ},
  Packet g w t h → 980 ≤ h → h ≤ 5433 → 0 < A → A < p7000 → 0 < B → B < p7000 →
  ((57711357/100000000:ℚ) - 162749920/(1000000*h) -
    (12814346/100000000)*(88021/A+88021/B)) * (h*88021) * (A*B*15356474362984) ≤
   ∑ i ∈ Finset.range (horizon h), (Module.finrank Ω (layers g w t h A B i) : ℚ)
end Iris71.Geo.Radial
end
/- AtlasRayScale71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
variable {M C v μ D E b l x : ℚ}
theorem cost_scale (hM : 0 < M) (hx : 0 < x) (he : M = x + l*D) :
    (4/(1-l*D/M)^2+(4001/1000)/(1-l*D/M))*x^2 = (8001/1000*x+4*l*D)*M := by
  have h : 1-l*D/M = x/M := by
    field_simp
    linarith
  rw [h]
  field_simp
  linarith only [he]
theorem adjust (hd : 0 ≤ D) (hb : 1 ≤ b) (hM : 0 < M) (he : E ≤ p7000*b*v)
    (ht : μ*p7000*b*M^2 ≤ C*D*E+(E+D)*M) (hc : 0 ≤ C) :
    (μ*M-D/p7000)*M ≤ (C*D+M)*v := by
  have hp : (0:ℚ) < p7000 := by unfold p7000;norm_num
  have hp' : 0 < (p7000:ℚ)*b := mul_pos hp (by linarith)
  have hv : C*D*E+(E+D)*M ≤ C*D*(p7000*b*v)+(p7000*b*v+D*b)*M :=
    add_le_add (mul_le_mul_of_nonneg_left he (mul_nonneg hc hd))
      (mul_le_mul_of_nonneg_right (add_le_add he (le_mul_of_one_le_right hd hb)) hM.le)
  apply le_of_mul_le_mul_left _ hp'
  have hq : (p7000:ℚ)*(D/p7000) = D := by field_simp
  calc
    _ = μ*p7000*b*M^2 - (p7000:ℚ)*(D/p7000)*b*M := by ring
    _ ≤ C*D*(p7000*b*v)+(p7000*b*v+D*b)*M - D*b*M := by
      rw [hq]
      exact sub_le_sub (ht.trans hv) le_rfl
    _ = _ := by ring
theorem unscale (hM : 0 < M) (hx : 0 < x) (he : M = x + l*D)
    (ht : (μ*M-D/p7000)*M ≤ ((4/(1-l*D/M)^2+(4001/1000)/(1-l*D/M))*D+M)*v) :
    (μ*(x+l*D)-D/p7000)*x^2 ≤ ((8001/1000*x+4*l*D)*D+x^2)*v := by
  apply le_of_mul_le_mul_right _ hM
  rw [← he]
  have hh := cost_scale hM hx he
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg x),
    congrArg (fun z : ℚ => z*D*v) hh]
end Iris71.Geo.Radial
end
end

/- AtlasRayLimit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
variable {f : MvPolynomial (Fin 2) Ω} {E b : ℕ} {v : ℚ}
theorem Fits.measure (p : Fits r q h) (v₀ : ValuePrice) (v₁ : NarrowValue)
    (pk : Packet g s t h) (hl : 980 ≤ h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hp : 0 < m) (hf : f ≠ 0) (he : degreeOf 0 f ≤ E) (hd : degreeOf 1 f ≤ d)
    (hc : ∀ z ∈ Γ, f ∈ thick ![point g s z 3,point g s z 0] m)
    (hb : 0 < b) (ht : r.μ*p7000*b < (Γ.card:ℚ)) (hk : (E:ℚ) ≤ p7000*b*v) :
    (m:ℚ) ≤ (r.L+r.α)*d+r.β*v := by
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  have hv : 0 ≤ v := nonneg_of_mul_nonneg_right (le_trans (Nat.cast_nonneg E) hk)
    (by have h₁ : 0 < (p7000:ℚ) := by norm_num [p7000]
        positivity)
  have hm : (0:ℚ) < m := by positivity
  by_cases ha : (m:ℚ) ≤ r.L*d
  · linarith only [ha,mul_nonneg p.α (Nat.cast_nonneg (α:=ℚ) d),mul_nonneg p.β.le hv]
  have hx : 0 < (m:ℚ)-r.L*d := sub_pos.mpr (lt_of_not_ge ha)
  have hu : r.L*d/m < 1 := (div_lt_one hm).mpr (lt_of_not_ge ha)
  rcases p.Lbound with hOld | ⟨hNew,hα,hdisc⟩
  case inr =>
    by_cases hbnd : (m:ℚ) ≤ (r.L+r.α)*d
    · exact hbnd.trans (le_add_of_nonneg_right (mul_nonneg p.β.le hv))
    have hq : weight134 h ≤ r.L :=
      (div_le_iff₀ (by unfold p7000; norm_num : (0:ℚ) < 134/1000*p7000)).mpr hNew
    have hd₀ : (0:ℚ) ≤ d := Nat.cast_nonneg _
    have hlim : weight134 h*d ≤ 1/2 * (m:ℚ) := by
      linarith only [mul_le_mul_of_nonneg_right hq hd₀,mul_le_mul_of_nonneg_right hα hd₀,hbnd]
    have hmd : weight134 h*d/m ≤ r.L*d/m :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq hd₀) hm.le
    have hz := v₁ pk hl hh hs hp hlim hf he hd hc
    have hm₁ := mul_le_mul_of_nonneg_right ht.le (sq_nonneg (m:ℚ))
    have hknee : cost knee134 ≤ 10000001/1000000 := by norm_num [cost,knee134]
    have hc' : cost (max knee134 (weight134 h*d/m)) ≤
        max (10000001/1000000) (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) := by
      rcases le_total (weight134 h*d/m) knee134 with h₀|h₀
      · rw [max_eq_left h₀]
        exact hknee.trans (le_max_left ..)
      rw [max_eq_right h₀]
      apply (cost_mono hmd hu).trans
      exact max_le_max (by norm_num : (89/10:ℚ) ≤ 10000001/1000000) le_rfl
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hd₀) (Nat.cast_nonneg (α:=ℚ) E)
    have h₂ := (hm₁.trans hz).trans (add_le_add h₁ le_rfl)
    have hnn := (cost_pos ((max_lt (by norm_num [knee134]) (hmd.trans_lt hu)) :
      max knee134 (weight134 h*d/m) < 1)).le.trans hc'
    have h₃ := adjust hd₀ hb' hm hk h₂ hnn
    rcases le_total (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) (10000001/1000000:ℚ) with hflat|hcurve
    · rw [max_eq_left hflat] at h₃
      exact p.flat_balanced hdisc hd₀ hm h₃
    rw [max_eq_right hcurve] at h₃
    have h₄ := unscale hm hx (by ring) h₃
    have h₅ := p.ceiling hd₀ hx h₄
    linarith only [h₅]
  have hr := radius_cap (d:=d) hp hOld
  have hz := v₀ pk hl hh hs hp (hr.trans_lt hu) hf he hd hc
  have h₀ := mul_le_mul_of_nonneg_right ht.le (sq_nonneg (m:ℚ))
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_mono hr hu) (Nat.cast_nonneg (α:=ℚ) d))
    (Nat.cast_nonneg (α:=ℚ) E)
  have h₂ := (h₀.trans hz).trans (add_le_add h₁ le_rfl)
  have h₃ := adjust (Nat.cast_nonneg d) hb' hm hk h₂ (cost_pos hu).le
  rcases le_total (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) (89/10:ℚ) with hflat|hcurve
  · rw [cost,max_eq_left hflat] at h₃
    have h₄ := p.flat_bound (Nat.cast_nonneg d) hm h₃
    linarith only [h₄]
  rw [cost,max_eq_right hcurve] at h₃
  have h₄ := unscale hm hx (by ring) h₃
  have h₅ := p.ceiling (Nat.cast_nonneg d) hx h₄
  linarith only [h₅]
end Iris71.Geo.Radial
end
end

/- AtlasRayLayer71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem Fits.layers_le (u : Fits r q h) :
    layers g s t h (q.a*q.A) (q.b*q.B) n ≤ bin q 0 0 := by
  intro Q hQ
  have hu := sections_le _ _ _ _ _ hQ
  rw [boxSpace,mem_restrictSupport_iff] at hu
  apply mem_bin.mpr
  intro e he
  obtain ⟨hd,hw,hs⟩ := hu he
  change e 0+e 1+e 2 ≤ 88021 at hd
  change e 1+2*e 2 ≤ 28892 at hw
  have ha : e 3 ≤ q.a*q.A-1 := hs 0
  have hb : e 4 ≤ q.b*q.B-1 := hs 1
  have hp := Nat.mul_pos u.a u.A
  have hp' := Nat.mul_pos u.b u.B
  simp only [allowed,mul_zero,add_zero]
  omega
structure LayerCaps (q : Tray) (i j d w A B τ : ℕ) : Prop where
  rank_le : j ≤ τ
  degree_le : τ ≤ w/2
  pos : 0 < q.y
  le : q.y ≤ q.x
  jd : j ≤ d
  jw : 2*j ≤ w
  total : d + q.x*i = 88021
  index : w + q.y*i = 28892
  left : A + q.a*i < q.a*q.A
  right : B + q.b*i < q.b*q.B
variable {A₀ B₀ : ℕ}
theorem Law.sizes (l : Law F J N D G) (hn : ¬F ∣ Q)
    (hj : (vertical F Q).rootMultiplicity G = j) (hq : Q ∈ bin (tray F A₀ B₀) i 0) :
    ∃ d w A B, LayerCaps (tray F A₀ B₀) i j d w A B (vertical F Q).natDegree ∧ Dims Q d w A B := by
  have hn' : Q ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  let q := tray F A₀ B₀
  have hd := mem_bin.mp hq
  obtain ⟨e,he⟩ := support_nonempty.mpr hn'
  have hu : allowed q i 0 e := hd e he
  unfold allowed at hu
  let d := 88021-q.x*i
  let w := 28892-q.y*i
  let A := q.a*q.A-q.a*i-1
  let B := q.b*q.B-q.b*i-1
  have hD : Dims Q d w A B := by
    intro a ha
    have h₀ : allowed q i 0 a := hd a ha
    unfold allowed at h₀
    unfold d w A B
    omega
  have hj' : j ≤ degreeOf 2 Q := hj ▸ l.root_le hn
  have h₂ : degreeOf 2 Q ≤ d := degreeOf_le_iff.mpr fun a ha => by
    have := (hD a ha).1
    omega
  have h₃ : degreeOf 2 Q ≤ w/2 := hD.bound
  refine ⟨d,w,A,B,?_,hD⟩
  change LayerCaps q i j d w A B (vertical F Q).natDegree
  have hs : j ≤ (vertical F Q).natDegree := hj ▸ l.root_degree hn
  have hc : (vertical F Q).natDegree ≤ degreeOf 2 Q :=
    Polynomial.natDegree_map_le.trans (unpack_degree 2 Q)
  refine ⟨hs,hc.trans h₃,l.balance.positive,l.balance.ordered,by omega,by omega,?_,?_,?_,?_⟩ <;>
    dsimp only [d,w,A,B] <;> omega
end Iris71.Geo.Radial
end
end

/- AtlasRayCaps71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
def boundK (q : Tray) (i j τ : ℕ) : ℚ :=
  (τ:ℚ) - j
def boundX (q : Tray) (i j τ : ℕ) : ℚ :=
  let x : ℚ := q.x
  let y : ℚ := q.y
  y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*boundK q i j τ
def boundV (q : Tray) (i j τ : ℕ) : ℚ :=
  let y : ℚ := q.y
  y*q.B+28892+1-2*y*i-2*j+(2*y-1)*boundK q i j τ
def sizesAt (q : Tray) (d w A B j τ : ℕ) : Fin 3 → ℕ :=
  verticalLimits q.x q.y q.a q.b d w A B j τ
theorem LayerCaps.k (a : LayerCaps q i j d w A B τ) :
    ((τ-j:ℕ):ℚ) ≤ boundK q i j τ := by
  rw [boundK,Nat.cast_sub a.rank_le]
theorem LayerCaps.first_bound (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    sizesAt q d w A B j τ 1 < p7000 := by
  have hw : w ≤ 28892 := by have := a.index;omega
  have hs : (τ-j) ≤ 14446 := by have := a.degree_le;omega
  have ht : A ≤ q.a*q.A := by have := a.left;omega
  have hy : 1 ≤ q.y := a.pos
  change q.y*(A+q.a*(τ-j))+q.a*(w-2*j+(q.y-1)*(τ-j)) < p7000
  refine lt_of_le_of_lt ?_ p.first
  calc
    _ ≤ q.y*(q.a*q.A+q.a*14446)+q.a*(28892+(q.y-1)*14446) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add ht (Nat.mul_le_mul_left _ hs)))
        (Nat.mul_le_mul_left _ (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hs)))
    _ = _ := by
      rw [show 2*q.y-1=q.y+(q.y-1) by omega]
      ring
end Iris71.Geo.Radial
end
end

/- AtlasRayWidth71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem LayerCaps.width (a : LayerCaps q i j d w A B τ) :
    (sizesAt q d w A B j τ 0:ℚ) ≤ boundX q i j τ := by
  have ht : (d:ℚ)+q.x*i = 88021 := by exact_mod_cast a.total
  have hw : (w:ℚ)+q.y*i = 28892 := by exact_mod_cast a.index
  have hx : 1 ≤ q.x := a.pos.trans_le a.le
  have hy : 1 ≤ q.y := a.pos
  have h₀ : 0 ≤ (q.x:ℚ)-q.y := sub_nonneg.mpr (by exact_mod_cast a.le)
  have h₁ : 0 ≤ (q.x:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast hx)
  have h₂ : 0 ≤ (q.y:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast hy)
  have h₃ : 0 ≤ (2:ℚ)*q.x*q.y-(q.y:ℚ)^2-q.x := by
    linarith only [mul_nonneg h₀ h₂,mul_nonneg (Nat.cast_nonneg (α:=ℚ) q.y) h₁]
  change ((q.y*(d-j+(q.x-1)*(τ-j))+(q.x-q.y)*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ) ≤ _
  dsimp only [boundX]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_sub a.jd,Nat.cast_sub hx,Nat.cast_sub a.le,Nat.cast_sub a.jw,Nat.cast_sub hy]
  have he := mul_le_mul_of_nonneg_left a.k h₃
  linarith only [he,congrArg (fun z : ℚ => q.y*z) ht,congrArg (fun z : ℚ => ((q.x:ℚ)-q.y)*z) hw]
theorem LayerCaps.height (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    (sizesAt q d w A B j τ 2:ℚ)+1 ≤ q.b*boundV q i j τ := by
  have hw : (w:ℚ)+q.y*i = 28892 := by exact_mod_cast a.index
  have hB : (B:ℚ)+q.b*i ≤ q.b*q.B := by exact_mod_cast a.right.le
  have hy : 1 ≤ q.y := a.pos
  have h₁ : 1 ≤ (q.b:ℚ) := by exact_mod_cast p.b
  have h₂ : 1 ≤ (q.y:ℚ) := by exact_mod_cast hy
  have h₃ : 0 ≤ (q.b:ℚ)*(2*q.y-1) := mul_nonneg (by positivity) (by linarith)
  change ((q.y*(B+q.b*(τ-j))+q.b*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)+1 ≤ _
  dsimp only [boundV]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_sub a.jw,Nat.cast_sub hy]
  have he := mul_le_mul_of_nonneg_left a.k h₃
  linarith only [he,h₁,congrArg (fun z : ℚ => q.b*z) hw,
    mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg q.y)]
theorem LayerCaps.combined (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    ((sizesAt q d w A B j τ 1 + p7000*sizesAt q d w A B j τ 2:ℕ):ℚ) ≤ p7000*q.b*boundV q i j τ := by
  have hp : 0 < (p7000:ℚ) := by norm_num [p7000]
  have ht : (sizesAt q d w A B j τ 1:ℚ) ≤ p7000 := by exact_mod_cast (a.first_bound p).le
  rw [Nat.cast_add,Nat.cast_mul]
  linarith only [ht,mul_le_mul_of_nonneg_left (a.height p) hp.le]
end Iris71.Geo.Radial
end
end

/- AtlasRayMean71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem cover_steps (h n i j : ℕ) :
    ∃ m : ℕ, n+1 ≤ 3*h*(i+j)+(47294+h)*m ∧
      (0 < m → 3*h*(i+j)+(47294+h)*(m-1) < n+1) := by
  have ex : ∃ m : ℕ, n+1 ≤ 3*h*(i+j)+(47294+h)*m := by
    exact ⟨n+1,le_trans (Nat.le_mul_of_pos_left _ (show 0 < 47294+h by omega))
      (Nat.le_add_left ..)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  intro h₀
  exact lt_of_not_ge (Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega))
theorem LayerCaps.vpos (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    0 ≤ boundV q i j τ := by
  have hp : 0 < (q.b:ℚ) := by exact_mod_cast p.b
  exact nonneg_of_mul_nonneg_right (le_trans (by positivity) (a.height p)) hp
theorem LayerCaps.finish (a : LayerCaps q i j d w A B τ) (p : Fits r q h)
    (hc : n+1 ≤ 3*h*(i+j)+(47294+h)*m)
    (hm : 0 < m → (m:ℚ) ≤ (r.L+r.α)*sizesAt q d w A B j τ 0 + r.β*boundV q i j τ) :
    (n+1:ℚ) ≤ (3*h:ℚ)*envelope r q i j τ := by
  have h₀ : (n+1:ℚ) ≤ (3*h:ℚ)*(i+j)+(47294+h:ℚ)*m := by exact_mod_cast hc
  have hp := a.vpos p
  have hs : 0 ≤ r.L+r.α := add_nonneg p.Lpos.le p.α
  have h₁ : (m:ℚ) ≤ (r.L+r.α)*boundX q i j τ+r.β*boundV q i j τ := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a.width hs) le_rfl)
    rcases Nat.eq_zero_or_pos m with h|h
    · rw [h,Nat.cast_zero]
      exact add_nonneg (mul_nonneg hs (by positivity)) (mul_nonneg p.β.le hp)
    exact hm h
  have h₂ := mul_le_mul_of_nonneg_right p.ebound (Nat.cast_nonneg (α:=ℚ) m)
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ r.e*(3*h) by exact (le_trans (by positivity) p.ebound))
  change (n+1:ℚ) ≤ (3*h:ℚ)*(i+(j:ℚ)+r.e*((r.L+r.α)*boundX q i j τ+r.β*boundV q i j τ))
  linarith only [h₀,h₂,h₃]
end Iris71.Geo.Radial
end
end

/- AtlasRayOrder71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem order_price (v : ValuePrice) (v₁ : NarrowValue) : OrderPrice := by
  intro g s t Γ h n i A B d P F Q G H r pk hl hh hs p _ig l u hz ht hq hn
  let j := (vertical F Q).rootMultiplicity G
  obtain ⟨d',w,A',B',c,hD⟩ := l.sizes hn (show (vertical F Q).rootMultiplicity G = j from rfl)
    (success_le p u.layers_le i hq)
  obtain ⟨m,hm,hstep⟩ := cover_steps h n i j
  apply c.finish u hm
  intro hpos
  have hw : w/2 < p7000 := by have := c.index;unfold p7000;omega
  obtain ⟨f,hf,hb,hV⟩ := l.vertical_sweep hD hn hw (show (vertical F Q).rootMultiplicity G = j from rfl)
    (show 3*h ≤ 47294+h by omega) (hstep hpos)
  have h₀ : ∀ k, degreeOf k f ≤ sizesAt (tray F A B) d' w A' B' j (vertical F Q).natDegree k := hb
  obtain ⟨hc,he,hd⟩ := collapse_bounds hf ((h₀ 1).trans_lt (c.first_bound u))
  refine u.measure v v₁ pk hl hh hs hpos hc
    (he.trans (Nat.add_le_add (h₀ 1) (Nat.mul_le_mul_left _ (h₀ 2))))
    (hd.trans (h₀ 0)) ?_ u.b ht (c.combined u)
  intro z he'
  apply collapse_order (seeds_eq g s z)
  apply hV _ (hz z he')
  change F^i*Q ∈ layers g s t h (planeA F*A) (planeB F*B) n at hq
  exact hq.2 _ ⟨z,hs he',rfl⟩
end Iris71.Geo.Radial
end
end

/- AtlasWide71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Free
open Koala7000.Plucker
open Koala6971.Order2 (Source2)
open Koala7000.FloorBeforeFrob (Poly5 sourceToPoly5)
open Koala7000.IsolatedJet22J (BaseField)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Module Finset
variable {h i j : ℕ} {U : Submodule L Source2}
variable {A₀ B₀ : ℕ}
def layer (A₀ B₀ : ℕ) (U : Submodule L Source2) (h i : ℕ) : Submodule L Source2 :=
  TriWeightedAmbient 88021 28892 28892 (28892/2) A₀ B₀ (131071+h) (horizon h - i) ⊓ U
instance finite_layer (A₀ B₀ : ℕ) (U : Submodule L Source2) (h i : ℕ) : Module.Finite L (layer A₀ B₀ U h i) := by
  unfold layer
  have hf : Module.Finite L (TriWeightedAmbient 88021 28892 28892 (28892/2) A₀
    B₀ (131071+h) (horizon h - i)) := (triWeightedAmbient_finite_and_finrank 88021 28892 28892 (28892/2) A₀
    B₀ (131071+h) (horizon h - i)).1
  exact Submodule.finiteDimensional_of_le (K:=L) (V:=Source2)
    (S₂:=TriWeightedAmbient 88021 28892 28892 (28892/2) A₀ B₀ (131071+h) (horizon h-i)) inf_le_left
theorem layer_le (hij : i ≤ j) : layer A₀ B₀ U h j ≤ layer A₀ B₀ U h i := by
  exact inf_le_inf_right _ (down_amb (Nat.sub_le_sub_left hij _))
theorem vanish (U : Submodule L Source2) (h : ℕ) : layer A₀ B₀ U h (horizon h) = ⊥ := by
  apply le_bot_iff.mp
  intro P hp
  apply (Submodule.mem_bot _).mpr
  have ht := hp.1
  rw [Nat.sub_self] at ht
  exact empty_amb (by omega) ht
def drop (A₀ B₀ : ℕ) (U : Submodule L Source2) (h i : ℕ) :=
  finrank L (layer A₀ B₀ U h i) - finrank L (layer A₀ B₀ U h (i+1))
theorem drops (U : Submodule L Source2) (h n : ℕ) :
    (∑ i ∈ range n, drop A₀ B₀ U h i) + finrank L (layer A₀ B₀ U h n) = finrank L (layer A₀ B₀ U h 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc,drop,Nat.sub_add_cancel,ih]
    exact Submodule.finrank_mono (layer_le (Nat.le_succ _))
theorem full_sum (U : Submodule L Source2) (h : ℕ) :
    ∑ i ∈ range (horizon h), drop A₀ B₀ U h i = finrank L (layer A₀ B₀ U h 0) := by
  have hx := drops (A₀:=A₀) (B₀:=B₀) U h (horizon h)
  rw [vanish, finrank_bot,add_zero] at hx
  exact hx
theorem choose_layer (hi : i < horizon h) :
    ∃ f : Fin (drop A₀ B₀ U h i) → Source2, (∀ a, f a ∈ layer A₀ B₀ U h i) ∧
      LinearIndependent BaseField (fun a (j l : ℕ) => slice (f a) j l) := by
  let W := horizon h - (i+1)
  let T := Amb 88021 28892 A₀ B₀ (131071+h)
  have le : layer A₀ B₀ U h i ≤ T (W+1) := by
    rw [show W+1 = horizon h-i by unfold W; omega]
    exact inf_le_left
  obtain ⟨n,f,hn,hf,ht⟩ := split_basis (E:=L) (M:=Source2) (layer A₀ B₀ U h i) (T W)
  have li := free_layer (fun a => le (hf a)) ht
  have eq : layer A₀ B₀ U h i ⊓ T W = layer A₀ B₀ U h (i+1) := by
    apply le_antisymm
    · exact fun _ h => ⟨h.2,h.1.2⟩
    · exact le_inf (layer_le (Nat.le_succ _)) inf_le_left
  rw [eq] at hn
  rw [show drop A₀ B₀ U h i = n by unfold drop; omega]
  exact ⟨f,hf,li⟩
open MvPolynomial (mem_restrictSupport_iff)
open Iris71.Geo (slots)
open Koala7000.FloorBeforeFrob (sourceToPoly5_caps)
variable {P : Source2}
theorem entry_box (hp : P ∈ layer A₀ B₀ U h i) :
    entry P ∈ boxSpace slots BaseField 88021 28892 ![A₀,B₀] := by
  have hh := sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hp.1)
  apply (mem_restrictSupport_iff _).mpr
  intro r hr
  obtain ⟨hd,_,hw,ha,hb⟩ := box5 (d:=88021) (w:=28892) (t:=28892)
    (u:=28892/2) (a:=A₀) (b:=B₀) hh hr
  refine ⟨hd,hw,?_⟩
  intro j; fin_cases j
  · exact ha
  · exact hb
end Atlas71.Physical.Free
end
end

/- AtlasWideSupply71 -/
section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Free
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (two_order specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K}
variable {a h : ℕ} {w : K} {U : Submodule L Source2}
variable {A₀ B₀ : ℕ}
-- Include the gain from omitting terms near the boundary of the ambient support.
def fund (A₀ B₀ h : ℕ) : ℤ :=
  balance h 64489 178363 (131071+h) 88021 28892 28892 (28892/2) 0 0 A₀ B₀ +
    ((A₀:ℤ)+1)*(B₀+1)*(6844299300705246703-3055804369439330*h)
theorem crop_value (h : ℕ) (hi : h ≤ 5433) :
    Atlas71.Crop.rebate 64489 88021 28892 4747 (131071+h-2*h) (64489*178363) 0 =
    36 * (6844299300705246703-3055804369439330*(h:ℤ)) + 12 := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold Atlas71.Crop.rebate Atlas71.Crop.locBase Atlas71.Crop.ambBase
  rw [hc]
  push_cast [Nat.cast_sub (show 2*h ≤ 131071+h by omega)]
  ring
structure Donor (A₀ B₀ : ℕ) (g : Decoders) (w : K) (t : Finset K) (h : ℕ) (U : Submodule L Source2) : Prop where
  lo : 980 ≤ h
  hi : h ≤ 5433
  rank : fund A₀ B₀ h ≤ (finrank L (layer A₀ B₀ U h 0) : ℤ)
  contact : ∀ i < horizon h, ∀ P ∈ layer A₀ B₀ U h i, ∀ z ∈ t,
    ∀ a b m : ℕ, (47294+h)*m + 3*h*(a+b) ≤ i →
      OrderAt (specialize (mixed a b P) (z-w)) (liftPoly (g z)) (m+1)
theorem obtain_donor (A₀ B₀ : ℕ) (c : Chord r g t B V F a w)
    (agree : ∀ z ∈ t, 178363 ≤ (marks r (g z)).card)
    (ha₀ : A₀ < K1.p) (hb₀ : B₀ < K1.p)
    (lo : a+980 ≤ B.natDegree) (hi : B.natDegree ≤ a+5433) :
    ∃ U, Donor A₀ B₀ g w t (B.natDegree-a) U := by
  let h := B.natDegree-a
  have hlo : 980 ≤ h := by unfold h; omega
  have hhi : h ≤ 5433 := by unfold h; omega
  obtain ⟨Dpole,⟨Crt⟩,hnode,hres⟩ := Paired7101.charts c (c:=h) (Nat.sub_le _ _)
  let word : I → L := fun i => algebraMap K L (r i)
  refine ⟨allowed Crt word,hlo,hhi,?_,?_⟩
  · have hbound := Atlas71.Crop.Diag.physical_rank_up (by omega : 0 < h)
      (by change h < 2130706433; omega) Dpole Crt word 64489 178363 (131071+h)
      88021 28892 0 0 A₀ B₀ 4747
      (by decide) (by decide) (by decide) (by omega) (by omega)
    have hr := crop_value h hhi
    rw [hr] at hbound
    change fund A₀ B₀ h ≤ (finrank L (layer A₀ B₀ (allowed Crt word) h 0) : ℤ)
    unfold fund layer allowed horizon
    rw [Nat.sub_zero]
    linarith only [hbound,show 0 ≤ ((A₀:ℤ)+1)*(B₀+1) by positivity]
  intro i hi P hP z hz u v m hm
  have hdeg : (liftPoly (g z)).natDegree ≤ 131071+h := by
    rw [liftPoly,Polynomial.natDegree_map]
    have hh := c.degree z hz
    unfold h
    omega
  have hit : ∀ j ∈ marks r (g z), (liftPoly (g z)).eval (nodeL j) = word j := by
    intro j hj
    have he := (Finset.mem_filter.mp hj).2
    dsimp only [liftPoly,nodeL,word]
    rw [Polynomial.eval_map_apply,he]
  obtain ⟨ha,⟨hp,h₀⟩,h₁⟩ := hP
  apply two_order (τ:=47294+h) (a:=u) (b:=v) (v:=i) (r:=0) (l:=0) ha
    (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz) hit (hres z hz)
    hnode h₀ h₁ le_rfl le_rfl
  · omega
  · exact (Nat.sub_add_cancel hi.le).le
  · exact hm
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField p7000)
open Iris71.Geo (physicalPoint slots Ω)
open scoped Classical
variable {i m b : ℕ} {P : Source2} {z : K} {d : Fin 5 →₀ ℕ}
theorem Donor.tag_support (s : Donor A₀ B₀ g w t h U) (hi : i < horizon h) (hp : P ∈ layer A₀ B₀ U h i)
    (hz : z ∈ t) (ht : tailSize d = m)
    (hm : (47294+h)*headSize d + 3*h*(m+a+b) ≤ i)
    (hd : d ∈ (around (physicalPoint g w z) (entry (mixed a b P))).support) : False := by
  have hx : i < 6*p7000 := hi.trans (small_height s.hi)
  have hh : 6 ≤ 3*h := by have := s.lo;omega
  induction m generalizing a b d with
  | zero =>
    have hm' : headSize d < p7000 := by
      have h₀ := Nat.mul_le_mul_right (headSize d) (by omega : 6 ≤ 47294+h)
      omega
    exact jet_support ht rfl hm' (s.contact i hi P hp z hz a b _ (by simpa using hm)) hd
  | succ m ih =>
    have hc : m+1 < p7000 := by
      have h₀ := Nat.mul_le_mul_left (3*h) (by omega : m+1 ≤ m+1+a+b)
      have h₁ := Nat.mul_le_mul_right (m+1) hh
      omega
    unfold tailSize at ht
    by_cases hz₃ : 0 < d 3
    · have hd' := remove_support hd hz₃ (by omega)
      rw [z_mixed] at hd'
      refine ih ?_ ?_ hd'
      · simp [tailSize];omega
      · simp [headSize] at hm ⊢
        rw [show m+(a+1)=m+1+a by omega];exact hm
    · have hd' := remove_support hd (by omega : 0 < d 4) (by omega)
      rw [v_mixed] at hd'
      refine ih ?_ ?_ hd'
      · simp [tailSize];omega
      · simp [headSize] at hm ⊢
        rw [show m+a+(b+1)=m+1+a+b by omega];exact hm
theorem Donor.level_order (s : Donor A₀ B₀ g w t h U) (hi : i < horizon h) (hp : P ∈ layer A₀ B₀ U h i)
    (hz : z ∈ t) :
    WOrd (loadWeights (47294+h) (3*h)) (physicalPoint g w z) (entry P) (i+1) := by
  intro d hd
  rw [weight_formula]
  by_contra! hc
  exact s.tag_support (a:=0) (b:=0) hi hp hz rfl (by simpa using Nat.le_of_lt_succ hc) hd
end Atlas71.Physical.Free
end
end

/- AtlasWideTotal71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Free
open Atlas71.Multi Iris71.Geo
open Koala7054.Columns Koala7000.Plucker
open Koala6971.Order2 (Source2)
open K1 (I K p)
open K1_14 (L)
open Koala73.Slices Koala73.Slices.Orbit
open Module Finset
open scoped Classical
variable {A B h i : ℕ} {U : Submodule L Source2}
variable {g : Decoders} {w : K} {t : Finset K}
def estimate (h A B : ℕ) : ℤ :=
  A * (B:ℤ)*(780079934180017378*h-219987801041508516925) -
    ((A:ℤ)+B)*h*15246162770275635472367
theorem earned (h A B : ℕ) :
    estimate h (A+1) (B+1) ≤ fund A B h := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold estimate fund balance
  rw [units,count,degree,income,rank,hc]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left loss
    (show 0 ≤ ((A:ℤ)+1+(B+1))*h by positivity)]
theorem estimate_rat (hh : 0 < h) (ha : 0 < A) (hb : 0 < B) :
    ((57711357/100000000:ℚ) - 162749920/(1000000*h) -
      (12814346/100000000)*(88021/A+88021/B)) * (h*88021) * (A*B*15356474362984) ≤
       (estimate h A B:ℚ) := by
  unfold estimate
  push_cast
  field_simp
  <;> ring_nf
  <;> linarith only [show 0 ≤ (A:ℚ) * B * h by positivity,show 0 ≤ (A:ℚ) * B by positivity,
      show 0 ≤ (A:ℚ) * h by positivity,show 0 ≤ (B:ℚ) * h by positivity]
theorem Donor.grade (s : Donor (A-1) (B-1) g w t h U) (hi : i < horizon h) :
    drop (A-1) (B-1) U h i ≤ finrank Ω (Radial.layers g w t h A B i) := by
  obtain ⟨p,hp,li⟩ := choose_layer (A₀:=A-1) (B₀:=B-1) (U:=U) hi
  refine sections_rank slots ![A-1,B-1] (marks5 g w t) MonomialOrder.lex _ (entry ∘ p)
    (entry_independent li) (fun j => entry_box (hp j)) ?_
  rintro j _ ⟨z,hz,rfl⟩
  exact ⟨physicalPoint g w z,rfl,s.level_order hi (hp j) hz⟩
theorem supply_price : Radial.SupplyPrice7101 := by
  intro g w t h A B pk lo hi ha ha' hb hb'
  obtain ⟨r,B₁,V,F,a,c,hc,he,_⟩ := pk
  obtain ⟨U,s⟩ := obtain_donor (A-1) (B-1) c hc (by exact (Nat.sub_le _ _).trans_lt ha')
    (by exact (Nat.sub_le _ _).trans_lt hb') (by omega) (by omega)
  rw [show B₁.natDegree-a=h by omega] at s
  have hx := earned h (A-1) (B-1)
  rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at hx
  have he' := hx.trans s.rank
  rw [← full_sum] at he'
  refine (estimate_rat (by omega : 0 < h) ha hb).trans ?_
  have he'' := Int.cast_le (R:=ℚ) |>.mpr he'
  rw [Int.cast_natCast,Nat.cast_sum] at he''
  exact he''.trans (sum_le_sum (fun i hi => Nat.cast_le.mpr (s.grade (mem_range.mp hi))))
end Atlas71.Physical.Free
end
end

/- AtlasRadClip71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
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
def meter (c b x : ℚ) := min b x * (min b x - c*b)
theorem Band.meter_upper (h₀ : Band u c) (hb : 0 ≤ b) (r : ℚ) :
    meter c b r ≤ r*(r-c*b) := by
  unfold meter
  rcases le_total r b with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h]
  have hc : 0 ≤ b-c*b := by nlinarith only [mul_le_mul_of_nonneg_right h₀.peak.le hb]
  exact mul_le_mul h (by linarith) hc (hb.trans h)
theorem Band.combine (h₀ : Band u c) (hb : 0 ≤ b) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    meter c b (v+r) ≤ meter c b v + meter c b r + 2*v*r := by
  have hx : min b (v+r) = min b (min b v + min b r) := by
    rcases le_total v b with a|a
    · rw [min_eq_right a]
      rcases le_total r b with h|h
      · rw [min_eq_right h]
      rw [min_eq_left h,min_eq_left (by linarith : b ≤ v+r),min_eq_left (by linarith : b ≤ v+b)]
    rw [min_eq_left a,min_eq_left (by linarith : b ≤ v+r),
      min_eq_left (le_add_of_nonneg_right (le_min hb hr))]
  have hm : meter c b (v+r) = meter c b (min b v+min b r) := by unfold meter;rw [hx]
  rw [hm]
  refine (h₀.meter_upper hb _).trans ?_
  unfold meter
  linarith only [mul_le_mul (min_le_right b v) (min_le_right b r) (le_min hb hr) hv]
theorem Band.light (h₀ : Band u c) (hb : 0 ≤ b) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hl : a ≤ c*b) :
    meter c b (a*v) ≤ a^2*(v*(v-1)) := by
  refine (h₀.meter_upper hb _).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg ha hv)]
theorem Band.heavy (h₀ : Band u c) (hb : 0 < b) (hk : a ≤ b) (hl : c*b < a) (n : ℕ) :
    meter c b (a*(n:ℚ)) ≤ (if 0 < n then a*(a-c*b) else 0) +
      b*(b-a)*((n:ℚ)*(n-1)) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [meter,min_eq_right hb.le]
  rw [ite_eq_left hn]
  rcases (show 1 ≤ n from hn).eq_or_lt with h|h
  · rw [←h,Nat.cast_one,mul_one,meter,min_eq_right hk]
    simp
  have ha := (mul_pos h₀.pos hb).trans hl
  have ht : 2 ≤ (n:ℚ) := by exact_mod_cast h
  have hx : b ≤ a*n := by
    linarith only [mul_le_mul_of_nonneg_right h₀.base hb.le,hl,
      mul_le_mul_of_nonneg_left ht ha.le,hb]
  rw [meter,min_eq_left hx]
  have hh : 2 ≤ (n:ℚ)*(n-1) := by nlinarith
  have hv : 0 ≤ c*b := (mul_pos h₀.pos hb).le
  have he := mul_le_mul_of_nonneg_left hh (mul_nonneg hb.le (sub_nonneg.mpr hk))
  linarith only [he,mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ b-a+c*b by linarith)]
theorem reduce_power (hb : 0 < b) (ha : 0 ≤ a) (c : ℚ) (n : ℕ) :
    meter c b (a*n) = meter c b (min b a * n) := by
  rcases le_total a b with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  have hh : 1 ≤ (n:ℚ) := by exact_mod_cast hn
  have hn₁ := le_mul_of_one_le_right ha hh
  have hn₂ := le_mul_of_one_le_right hb.le hh
  unfold meter
  rw [min_eq_left (h.trans hn₁),min_eq_left hn₂]
end Iris71.Geo.Radial
end
end

/- AtlasRadOrd71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
open MvPolynomial (mem_support_iff degreeOf_le_iff)
def ord (x : Fin 2 → Ω) (f : W₂) := lowest (fun _ => 1) (around x f)
theorem thick_ord (hf : f ≠ 0) : f ∈ thick x i ↔ i ≤ ord x f := by
  rw [in_thick,ord,← WOrd.iff_lowest hf]
  unfold WOrd
  simp only [← Finsupp.degree_eq_weight_one]
  constructor
  · exact fun h a ha => le_of_not_gt fun hh => mem_support_iff.mp ha (h a hh)
  exact fun h a ha => Classical.byContradiction fun hh => ha.not_ge (h a (mem_support_iff.mpr hh))
theorem ord_pos (hf : f ≠ 0) : 0 < ord x f ↔ aeval x f = 0 := by
  rw [← thick_one,thick_ord hf]
  rfl
theorem ord_prod (hf : f ≠ 0) (hq : q ≠ 0) (x : Fin 2 → Ω) :
    ord x (f*q) = ord x f + ord x q := by
  unfold ord
  rw [map_mul]
  exact lowest_mul _ ((map_ne_zero_iff _ (around_injective x)).mpr hf)
    ((map_ne_zero_iff _ (around_injective x)).mpr hq)
theorem ord_pow (hf : f ≠ 0) (x : Fin 2 → Ω) (k : ℕ) :
    ord x (f^k) = k * ord x f := by
  induction k with
  | zero =>
    rw [pow_zero,zero_mul]
    exact Nat.eq_zero_of_not_pos fun h => one_ne_zero
      ((map_one _).symm.trans ((ord_pos one_ne_zero).mp h))
  | succ k ih => rw [pow_succ,ord_prod (pow_ne_zero _ hf) hf,ih,Nat.succ_mul]
def entry (f : W₂) : G (Fin 2) := fun i => degreeOf i f
theorem rectangle (f : W₂) : f ∈ cube Ω (entry f) :=
  (MvPolynomial.mem_restrictSupport_iff Ω).mpr fun _ hv i => degreeOf_le_iff.mp le_rfl _ hv
def length (f : W₂) : ℚ := degreeOf 0 f
def depth (f : W₂) : ℚ := degreeOf 1 f
def area (f : W₂) : ℚ := length f * depth f
theorem cross (hi : Set.InjOn X₀ (Δ:Set K)) (hf : f ≠ 0) (hh : q ≠ 0) (hq : IsRelPrime f q) :
    ∑ z ∈ Δ, (ord (X₀ z) f:ℚ)*ord (X₀ z) q ≤ length f*depth q+depth f*length q := by
  have hx := box_intersection (r:=fun z => ord (X₀ z) f) (s:=fun z => ord (X₀ z) q) hi hf hq (rectangle f) (rectangle q)
    (fun _ _ => (thick_ord hf).mpr le_rfl)
    (fun _ _ => (thick_ord hh).mpr le_rfl)
  simpa only [entry,length,depth] using hx
theorem has_deriv (hf : Prime f) : ∃ i, pderiv i f ≠ 0 := by
  by_contra! hv
  obtain ⟨q,hq⟩ := extract_power (p:=p7000) hv
  exact not_irreducible_pow (by decide : p7000 ≠ 1) (hq.symm ▸ hf.irreducible : Irreducible (q^p7000))
theorem diagonal (hi : Set.InjOn X₀ (Δ:Set K)) (hf : Prime f) :
    ∑ z ∈ Δ, (ord (X₀ z) f:ℚ)*((ord (X₀ z) f:ℚ)-1) ≤ 2*area f := by
  obtain ⟨i,hi'⟩ := has_deriv hf
  have hn : ¬ f ∣ pderiv i f := fun h =>
    (partial_smaller hi').not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain h hi')
  have he : pderiv i f ∈ cube Ω (entry f) := by
    apply (MvPolynomial.mem_restrictSupport_iff Ω).mpr
    intro m hm j
    exact (show m j ≤ (m+Finsupp.single i 1 : Fin 2 →₀ ℕ) j by simp).trans
      (degreeOf_le_iff.mp le_rfl _ (support_partial hm))
  have hd (x : Fin 2 → Ω) : pderiv i f ∈ thick x (ord x f-1) := by
    rw [thick_ord hi']
    unfold ord
    rw [← WOrd.iff_lowest hi']
    exact ((WOrd.iff_lowest (x:=x) (w:=fun _ => 1) hf.ne_zero).mpr le_rfl).partial i
  have hh := box_intersection hi hf.ne_zero (hf.irreducible.isRelPrime_iff_not_dvd.mpr hn) (rectangle f) he (r:=fun z => ord (X₀ z) f)
    (s:=fun z => ord (X₀ z) f-1) (fun _ _ => (thick_ord hf.ne_zero).mpr le_rfl) (fun z _ => hd _)
  refine le_trans (sum_le_sum fun z hz => ?_) (hh.trans_eq ?_)
  · exact mul_le_mul_of_nonneg_left (by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show ord (X₀ z) f ≤ ord (X₀ z) f-1+1 by omega)) (Nat.cast_nonneg _)
  unfold area length depth entry
  ring
end Iris71.Geo.Radial
end
end

/- AtlasRadScore71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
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
variable {μ : ℚ}
theorem length_nn (f : W₂) : 0 ≤ length f := Nat.cast_nonneg _
theorem depth_nn (f : W₂) : 0 ≤ depth f := Nat.cast_nonneg _
theorem area_nn (f : W₂) : 0 ≤ area f := mul_nonneg (length_nn f) (depth_nn f)
theorem length_mul (hf : f ≠ 0) (hq : q ≠ 0) : length (f*q) = length f + length q := by
  rw [length,MvPolynomial.degreeOf_mul_eq hf hq,Nat.cast_add];rfl
theorem depth_mul (hf : f ≠ 0) (hq : q ≠ 0) : depth (f*q) = depth f + depth q := by
  rw [depth,MvPolynomial.degreeOf_mul_eq hf hq,Nat.cast_add];rfl
theorem power_size (hf : f ≠ 0) (k : ℕ) :
    length (f^k) = k*length f ∧ depth (f^k) = k*depth f := by
  induction k with
  | zero => simp [length,depth]
  | succ k ih =>
    rw [pow_succ,length_mul (pow_ne_zero _ hf) hf,depth_mul (pow_ne_zero _ hf) hf,ih.1,ih.2]
    push_cast
    constructor <;> ring
def PointPrice (X₀ : K → Fin 2 → Ω) (Δ : Finset K) (μ : ℚ) :=
  ∀ f : W₂, Prime f → μ*depth f < 1 →
    ∑ z ∈ Δ, (if 0 < ord (X₀ z) f then (1:ℚ) else 0) ≤
      cost (μ*depth f)*area f + (length f+depth f)
def score (X₀ : K → Fin 2 → Ω) (Δ : Finset K) (c b : ℚ) (f : W₂) :=
  ∑ z ∈ Δ, meter c b (ord (X₀ z) f)
def bill (c b : ℚ) (f : W₂) := 2*area f + (1-c)*b*(length f+depth f)
theorem score_unit (h₀ : Band u c) (hb : 0 ≤ b) (hf : IsUnit f) :
    score X₀ Δ c b f ≤ bill c b f := by
  have he (z : K) : ord (X₀ z) f = 0 := by
    apply Nat.eq_zero_of_not_pos
    rw [ord_pos hf.ne_zero]
    exact (hf.map (aeval (X₀ z))).ne_zero
  simp only [score,he,Nat.cast_zero,meter,min_eq_right hb,zero_mul,sum_const_zero]
  exact add_nonneg (mul_nonneg (by norm_num) (area_nn f)) (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hb) (add_nonneg (length_nn f) (depth_nn f)))
theorem score_product (hi : Set.InjOn X₀ (Δ:Set K)) (h₀ : Band u c)
    (hb : 0 ≤ b) (hf : f ≠ 0) (hq : q ≠ 0) (hn : IsRelPrime f q)
    (h₁ : score X₀ Δ c b f ≤ bill c b f) (h₂ : score X₀ Δ c b q ≤ bill c b q) :
    score X₀ Δ c b (f*q) ≤ bill c b (f*q) := by
  have hx := cross hi hf hq hn
  have hu (z : K) (_ : z ∈ Δ) :
      meter c b (ord (X₀ z) (f*q)) ≤ meter c b (ord (X₀ z) f) +
        meter c b (ord (X₀ z) q) + 2*((ord (X₀ z) f:ℚ)*ord (X₀ z) q) := by
    rw [ord_prod hf hq,Nat.cast_add,← mul_assoc]
    exact h₀.combine hb (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine (sum_le_sum hu).trans ?_
  simp only [sum_add_distrib,← mul_sum]
  unfold score bill area at *
  rw [length_mul hf hq,depth_mul hf hq]
  linarith only [h₁,h₂,hx]
end Iris71.Geo.Radial
end
end

/- AtlasRadPower71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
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
variable {μ : ℚ}
def allowance (c b a : ℚ) (f : W₂) := 2*a^2*area f + (1-c)*b*a*(length f+depth f)
theorem allowance_mono (h₀ : Band u c) (hb : 0 < b) (ha : 0 ≤ a) (hk : a ≤ r) (f : W₂) :
    allowance c b a f ≤ allowance c b r f := by
  have := area_nn f
  have := length_nn f
  have := depth_nn f
  have := sub_nonneg.mpr h₀.peak.le
  unfold allowance
  gcongr
theorem allowance_of_power (hf : f ≠ 0) (k : ℕ) :
    allowance c b k f = bill c b (f^k) := by
  unfold allowance bill area
  rw [(power_size hf k).1,(power_size hf k).2]
  ring
theorem prime_meter (hi : Set.InjOn X₀ (Δ:Set K)) (h₀ : Band u c)
    (hb : 0 < b) (hc : PointPrice X₀ Δ μ) (hf : Prime f)
    (ha : 0 ≤ a) (hk : a ≤ b) (hd : μ*depth f*a ≤ u*b) :
    (∑ z ∈ Δ, meter c b (a*(ord (X₀ z) f:ℚ))) ≤ allowance c b a f := by
  have hL := add_nonneg (length_nn f) (depth_nn f)
  have hD := diagonal hi hf
  have hA := area_nn f
  rcases le_or_gt a (c*b) with hl|hl
  · refine (sum_le_sum (fun z (_ : z ∈ Δ) => h₀.light hb.le ha
      (Nat.cast_nonneg (α:=ℚ) (ord (X₀ z) f)) hl)).trans ?_
    rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left hD (sq_nonneg a)).trans ?_
    unfold allowance
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hb.le) ha) hL]
  obtain ⟨hu,he⟩ := h₀.power hb hk hl hd
  have hp := hc _ hf hu
  have h₁ (z : K) (_ : z ∈ Δ) := h₀.heavy hb hk hl (ord (X₀ z) f)
  refine (sum_le_sum h₁).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have hs : ∑ z ∈ Δ, (if 0 < ord (X₀ z) f then a*(a-c*b) else 0) =
      a*(a-c*b) * ∑ z ∈ Δ, (if 0 < ord (X₀ z) f then (1:ℚ) else 0) := by
    rw [mul_sum]
    simp
  rw [hs]
  refine (add_le_add (mul_le_mul_of_nonneg_left hp (mul_nonneg ha (sub_nonneg.mpr hl.le)))
    (mul_le_mul_of_nonneg_left hD (mul_nonneg hb.le (sub_nonneg.mpr hk)))).trans ?_
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right he hA,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk ha) hL]
theorem power_meter (hi : Set.InjOn X₀ (Δ:Set K)) (h₀ : Band u c)
    (hb : 0 < b) (hc : PointPrice X₀ Δ μ) (hf : Prime f) (hm : 0 ≤ μ)
    (hd : μ*depth (f^k) ≤ u*b) : score X₀ Δ c b (f^k) ≤ bill c b (f^k) := by
  rw [← allowance_of_power hf.ne_zero]
  let a := min b (k:ℚ)
  have ha : 0 ≤ a := le_min hb.le (Nat.cast_nonneg _)
  have hk : a ≤ k := min_le_right _ _
  rw [(power_size hf.ne_zero k).2,← mul_assoc,mul_right_comm] at hd
  have he := (mul_le_mul_of_nonneg_left hk (mul_nonneg hm (depth_nn f))).trans hd
  refine le_trans ?_ (allowance_mono h₀ hb ha hk f)
  refine le_trans (le_of_eq ?_) (prime_meter hi h₀ hb hc hf ha (min_le_left _ _) he)
  apply sum_congr rfl
  intro z _
  rw [ord_pow hf.ne_zero,Nat.cast_mul]
  exact reduce_power hb (Nat.cast_nonneg _) _ _
end Iris71.Geo.Radial
end
end

/- AtlasRadBill71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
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
variable {μ : ℚ}
theorem score_bound (hi : Set.InjOn X₀ (Δ:Set K)) (h₀ : Band u c)
    (hb : 0 < b) (hc : PointPrice X₀ Δ μ) (hm : 0 ≤ μ)
    (hf : f ≠ 0) (hd : μ*depth f ≤ u*b) : score X₀ Δ c b f ≤ bill c b f := by
  induction f using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact (hf rfl).elim
  | h1 hx => exact score_unit h₀ hb.le hx
  | hpr i hp => exact power_meter hi h₀ hb hc hp hm hd
  | @hcp x y hq hx hy =>
    have h₁ := left_ne_zero_of_mul hf
    have h₂ := right_ne_zero_of_mul hf
    rw [depth_mul h₁ h₂, mul_add] at hd
    exact score_product hi h₀ hb.le h₁ h₂ hq
      (hx h₁ (le_trans (le_add_of_nonneg_right (mul_nonneg hm (depth_nn y))) hd))
      (hy h₂ (le_trans (le_add_of_nonneg_left (mul_nonneg hm (depth_nn x))) hd))
theorem repeat_bound (hi : Set.InjOn X₀ (Δ:Set K)) (hc : PointPrice X₀ Δ μ)
    (hm : 0 ≤ μ) (hp : 0 < m) (hl : u < 1) (hu : μ*d ≤ u*m)
    (hf : f ≠ 0) (ha : degreeOf 0 f ≤ e) (hd : degreeOf 1 f ≤ d)
    (hq : ∀ z ∈ Δ, f ∈ thick (X₀ z) m) :
    (Δ.card:ℚ)*m^2 ≤ cost u*d*e + (e+(d:ℚ))*m := by
  have hb : (0:ℚ) < m := by exact_mod_cast hp
  obtain ⟨c,h₀⟩ := band (nonneg_of_mul_nonneg_left
    ((mul_nonneg hm (Nat.cast_nonneg _)).trans hu) hb) hl
  have hh : length f ≤ (e:ℚ) := Nat.cast_le.mpr ha
  have hv : depth f ≤ (d:ℚ) := Nat.cast_le.mpr hd
  have hz := score_bound hi h₀ hb hc hm hf ((mul_le_mul_of_nonneg_left hv hm).trans hu)
  have he : score X₀ Δ c m f = Δ.card * ((1-c)*(m:ℚ)^2) := by
    unfold score
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro z hz
    simp only [meter,min_eq_left (Nat.cast_le (α:=ℚ) |>.mpr ((thick_ord hf).mp (hq z hz)))]
    ring
  rw [he] at hz
  have hr : area f ≤ (d:ℚ)*e := by
    rw [mul_comm]; exact mul_le_mul hh hv (depth_nn f) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h₀.peak)
  unfold bill at hz
  linarith only [hz,hr,congrArg (fun t => t*(d:ℚ)*e) h₀.ratio,
    mul_le_mul_of_nonneg_left (add_le_add hh hv) (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hb.le)]
end Iris71.Geo.Radial
end
end

/- AtlasRadCeil71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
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
variable {μ : ℚ}
open Koala7014.IsolatedJet22J (Kcost1 lamMode1 n7014)
def weight (h : ℕ) : ℚ := (9920+h)/((129/1000)*p7000:ℚ)
theorem weight_nn (h : ℕ) : 0 ≤ weight h := by unfold weight; positivity
theorem radius_eq (h d m : ℕ) : radius h d m = weight h * d / m := by
  rw [radius,weight,div_mul_eq_mul_div,div_div_eq_mul_div]
  ring
theorem lam_d (lo : 980 ≤ h) (hi : h ≤ 5433) (d : ℕ) :
    lamMode1 178363 (131071+h) (d,0,0,0) ≤ max 18720360 ((9920+h)*d) := by
  simpa using Koala7014.IsolatedJet22J.lam_upper (s:=(d,0,0,0)) (Nat.zero_le d) lo hi
theorem weight_eps (hl : weight h*d < 1) :
    1000*((9920+h)*d) < 129 * p7000 := by
  rw [weight,div_mul_eq_mul_div] at hl
  have hp : (0:ℚ) < p7000 := by norm_num [p7000]
  have hr : (1000:ℚ)*((9920+h)*d) < 129*p7000 := by
    have hv := (div_lt_iff₀ (by positivity)).mp hl
    norm_num [p7000] at hv ⊢
    linarith
  exact_mod_cast hr
theorem eps (lo : 980 ≤ h) (hi : h ≤ 5433) (hl : weight h*d < 1) :
    1000 * lamMode1 178363 (131071+h) (d,0,0,0) < 129 * p7000 := by
  have ha := lam_d lo hi d
  have hb := weight_eps hl
  unfold p7000 at *
  omega
theorem below_p (hl : weight h*d < 1) : d < p7000 := by
  have hx := weight_eps hl
  nlinarith
theorem ceil_price {D N : ℕ} (hn : 0 < N) (hd : N ≤ D) (hu : u < 1)
    (he : (N:ℚ) = (1-u)*D) :
    (((40000 * D * (D + N) + N * N - 1) / (N * N) : ℕ):ℚ) ≤ 10000*cost u := by
  let A := (40000 * D * (D + N) + N * N - 1) / (N * N)
  have ha : A * (N*N) ≤ 40000*D*(D+N)+N*N :=
    le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)
  have hb : (A:ℚ)*((N:ℚ)*N) ≤ 40000*(D:ℚ)*(D+N)+N*N := by exact_mod_cast ha
  have hc : (N:ℚ)*N ≤ (D:ℚ)*N :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _)
  have hj : 4*D^2+4001/1000*(D:ℚ)*N ≤ cost u * ((N:ℚ)*N) := by
    rw [he,←sq,mul_pow,← mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right (cost_curve hu) (sq_nonneg (D:ℚ))]
  have hx : (0:ℚ) < N := Nat.cast_pos.mpr hn
  apply le_of_mul_le_mul_right _ (mul_pos hx hx)
  change (A:ℚ)*_ ≤ _
  linarith only [hb,hc,hj,mul_nonneg (Nat.cast_nonneg (α:=ℚ) D) hx.le]
theorem ceil_price_of {D l : ℕ} (hx : 1000*l < D) (hu : u < 1)
    (hval : (1000:ℚ)*l ≤ u*D) :
    let N := D-1000*l
    (((40000 * D * (D + N) + N * N - 1) / (N * N) : ℕ):ℚ) ≤ 10000*cost u := by
  have hp : (0:ℚ) < D := by exact_mod_cast Nat.zero_lt_of_lt hx
  have he : (1000:ℚ)*l/D ≤ u := (div_le_iff₀ hp).mpr hval
  apply le_trans _ (mul_le_mul_of_nonneg_left (cost_mono he hu) (by norm_num : (0:ℚ) ≤ 10000))
  refine ceil_price (Nat.sub_pos_of_lt hx) (Nat.sub_le _ _) (he.trans_lt hu) ?_
  rw [Nat.cast_sub hx.le]
  push_cast
  field_simp
  <;> ring
theorem val_price (lo : 980 ≤ h) (hi : h ≤ 5433) (hl : weight h*d < 1) :
    (Kcost1 178363 (131071+h) (d,0,0,0):ℚ) ≤ 10000*cost (weight h*d) := by
  have hx := eps lo hi hl
  have hm := cost_lower (mul_nonneg (weight_nn h) (Nat.cast_nonneg d)) hl
  have hr := lam_d lo hi d
  rcases le_max_iff.mp hr with hd|hd
  · have hc := (Quartz71.Curve.cost_low hd).2
    exact (Nat.cast_le.mpr hc).trans (by push_cast; linarith only [hm])
  unfold Kcost1
  dsimp only
  rw [Nat.cast_max]
  refine max_le ?_ (ceil_price_of hx hl ?_)
  · push_cast
    linarith only [hm]
  · have hd' := Nat.cast_le (α:=ℚ) |>.mpr hd
    rw [weight]
    push_cast at hd' ⊢
    norm_num [p7000]
    linarith only [hd']
end Iris71.Geo.Radial
end
end

/- AtlasRadExtract71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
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
variable {μ : ℚ}
open MvPolynomial
local notation "Raw" => MvPolynomial (Fin 2) BaseField
local notation "Poly" => MvPolynomial (Fin 4) BaseField
def extract (l : Ω →ₗ[BaseField] BaseField) (F : W₂) : Raw :=
  ∑ m ∈ F.support, monomial m (l (F.coeff m))
theorem extract_support (l : Ω →ₗ[BaseField] BaseField) (F : W₂) (m : Fin 2 →₀ ℕ) :
    (extract l F).coeff m = l (F.coeff m) := by
  classical
  rw [extract,coeff_sum,Finset.sum_eq_single m,coeff_monomial,ite_eq_left rfl]
  · intro n _ h
    simp [coeff_monomial,h]
  · intro h
    simp [notMem_support_iff.mp h]
theorem extract_eval (l : Ω →ₗ[BaseField] BaseField) (F : W₂) (y : Fin 2 → BaseField) :
    eval (y) (extract l F) = l (aeval ((algebraMap BaseField Ω) ∘ y) F) := by
  rw [extract,map_sum,aeval_eq_eval,eval_eq,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hh := map_smul l
    (∏ i ∈ m.support, y i ^ m i) (F.coeff m)
  rw [Algebra.smul_def,smul_eq_mul,map_prod] at hh
  simp only [map_pow] at hh
  rw [eval_monomial,mul_comm (F.coeff m),mul_comm (l (F.coeff m))]
  exact hh.symm
def vmap : Fin 2 → Fin 4 := ![3,0]
theorem vmap_inj : Function.Injective vmap := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : vmap _ ≠ vmap _) h)
theorem descend (hf : f ≠ 0) : ∃ F : Poly, F ≠ 0 ∧ degreeOf 1 F = 0 ∧
    degreeOf 2 F = 0 ∧ degreeOf 0 F ≤ degreeOf 1 f ∧ degreeOf 3 F ≤ degreeOf 0 f ∧
    ∀ y : Fin 4 → BaseField, aeval ((algebraMap BaseField Ω) ∘ y ∘ vmap) f = 0 →
      eval y F = 0 := by
  obtain ⟨a,ha⟩ := support_nonempty.mpr hf
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero BaseField (MvPolynomial.mem_support_iff.mp ha)
  have hn : extract l f ≠ 0 := by
    intro hz
    exact hl (by rw [← extract_support,hz];rfl)
  have he (i : Fin 2) : degreeOf (vmap i) (rename vmap (extract l f)) ≤ degreeOf i f := by
    rw [degreeOf_rename_of_injective vmap_inj]
    apply degreeOf_le_iff.mpr
    intro b hb
    rw [MvPolynomial.mem_support_iff,extract_support] at hb
    exact le_degreeOf_of_mem_support i (MvPolynomial.mem_support_iff.mpr
      (fun h => hb (by rw [h,map_zero])))
  have ho (i : Fin 4) (hi : ∀ j, vmap j ≠ i) :
      degreeOf i (rename vmap (extract l f)) = 0 := by
    by_contra hh
    obtain ⟨j,_,hj⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hh)
    exact hi j hj
  refine ⟨rename vmap (extract l f), (map_ne_zero_iff _ (rename_injective vmap vmap_inj)).mpr hn,
    ho 1 (by intro j;fin_cases j <;> decide),
    ho 2 (by intro j;fin_cases j <;> decide), he 1,he 0,?_⟩
  intro y hy
  rw [← aeval_eq_eval,aeval_rename,aeval_eq_eval,extract_eval,hy,map_zero]
end Iris71.Geo.Radial
end
end

/- AtlasRadLabel71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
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
variable {μ : ℚ}
def pair (g : Decoders) (w z : K) : Fin 2 → Ω := ![point g w z 3,point g w z 0]
theorem pair_injective (g : Decoders) (w : K) : Function.Injective (pair g w) := by
  intro a b h
  have hx : point g w a 3 = point g w b 3 := congrFun h 0
  rw [third,third] at hx
  exact label_injective (sub_left_inj.mp hx)
open MvPolynomial
theorem horizontal (hf : f ≠ 0) (hd : degreeOf 1 f = 0)
    (hs : ∀ z ∈ Δ, aeval (pair g w z) f = 0) : (Δ.card:ℚ) ≤ length f := by
  let j : K → Fin 2 → Ω := fun z => ![point g w z 3,0]
  have hi : Set.InjOn j (Δ:Set K) := by
    intro a _ b _ h
    have hx : point g w a 3 = point g w b 3 := congrFun h 0
    rw [third,third] at hx
    exact label_injective (sub_left_inj.mp hx)
  have hz (z : K) (hz : z ∈ Δ) : aeval (j z) f = 0 := by
    rw [← hs z hz,aeval_eq_eval,aeval_eq_eval,eval_eq',eval_eq']
    apply sum_congr rfl
    intro a ha
    have he := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 ha).trans hd.le)
    simp [Fin.prod_univ_two,he,pair,j]
  have hn : ¬ MvPolynomial.X 1 ∣ f := by
    intro he
    have := var_dvd 1 he hf
    simp [hd] at this
  have ht := cross hi (X_ne_zero 1) hf (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr hn)
  have hl (z : K) (hz' : z ∈ Δ) : (1:ℚ) ≤
      (ord (j z) (MvPolynomial.X 1):ℚ)*ord (j z) f := by
    have ha : 1 ≤ ord (j z) (MvPolynomial.X 1) :=
      (ord_pos (X_ne_zero 1)).mpr (by rw [aeval_X];rfl)
    have hb : 1 ≤ ord (j z) f := (ord_pos hf).mpr (hz z hz')
    exact_mod_cast (show 1 ≤ ord (j z) (MvPolynomial.X 1)*ord (j z) f from Nat.mul_pos ha hb)
  simpa [length,depth,hd] using (sum_le_sum hl).trans ht
end Iris71.Geo.Radial
end
end

/- AtlasRadSimple71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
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
variable {μ : ℚ}
open Quartz71.Curve (Model Family selectedJet value)
open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
theorem num_bound (lo : 980 ≤ h) (hi : h ≤ 5433) (hl : weight h*d < 1)
    (h₀ : 10000 * Δ.card ≤ 10000*d + 10000*e + Kcost1 178363 (131071+h) (d,0,0,0)*d*e) :
    (Δ.card:ℚ) ≤ cost (weight h*d)*(e*(d:ℚ)) + (e+(d:ℚ)) := by
  have hn : 10000 * (Δ.card:ℚ) ≤ 10000*d + 10000*e +
      (Kcost1 178363 (131071+h) (d,0,0,0):ℚ)*d*e := by exact_mod_cast h₀
  have hd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (val_price lo hi hl)
    (Nat.cast_nonneg d)) (Nat.cast_nonneg e)
  linarith only [hd,hn]
theorem simple_bound (pk : Packet g w Γ h) (lo : 980 ≤ h) (hi : h ≤ 5433)
    (hs : Δ ⊆ Γ) (hf : f ≠ 0) (hl : weight h*depth f < 1)
    (hv : ∀ z ∈ Δ, aeval (pair g w z) f = 0) :
    (Δ.card:ℚ) ≤ cost (weight h*depth f)*area f + (length f+depth f) := by
  rcases Nat.eq_zero_or_pos (degreeOf 1 f) with he|he
  · simpa [area,depth,he] using horizontal hf he hv
  obtain ⟨r,B,V,Q,a,q,hq⟩ := pk.input lo hi
  let M : Model := ⟨r,h,w⟩
  let G : Family M Γ := ⟨g,fun z hz =>
    { bad := ⟨marks r (g z),q.hits z hz⟩
      scalar_degree := by
        right
        have h₀ := q.degree z hz
        have h₁ := q.lower
        simp only [M]
        omega
      scalar_hits := fun i hi => (Finset.mem_filter.mp hi).2 },q.inj⟩
  obtain ⟨F,hn,h₁,h₂,hd,ha,hf⟩ := descend hf
  have hy (z : K) : ((algebraMap BaseField Ω) ∘ selectedJet value M G z ∘ vmap) = pair g w z := by
    funext i
    fin_cases i <;> rfl
  refine num_bound (d:=degreeOf 1 f) (e:=degreeOf 0 f) lo hi hl ?_
  have hp : 1000 * lamMode1 178363 (131071 + M.overhead.toNat) (degreeOf 1 f,0,0,0) < 129*p7000 := by
    simpa only [M,Int.toNat_natCast] using eps (d:=degreeOf 1 f) lo hi hl
  have ht := Quartz71.Curve.value_plane M G (by simp [M]) (by simp [M]; omega) hs hn h₁ h₂ hd ha
    he (Nat.le_succ _) (below_p hl) hp le_rfl (fun z hz => hf _ (by rw [hy];exact hv z hz))
  simpa only [M,Int.toNat_natCast] using ht
end Iris71.Geo.Radial
end
end
end

-- Source module Sky105
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisAxisCue -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
structure Cue where
  A : ℕ
  B : ℕ
  μ : ℕ
  α : ℕ
  β : ℕ
  c : ℕ
  t : ℕ
  step : ℕ
  num : ℕ
  alt : Bool := false
def scale12 : ℕ := 1000000000000
def capL (hi : ℕ) := (9920+hi)*1000*scale12/(129*p7000)+1
def cap134 (hi : ℕ) := (9920+hi)*1000*scale12/(134*p7000)+1
def Cue.slope (u : Cue) (hi : ℕ) := if u.alt then cap134 hi else capL hi
def capE (lo : ℕ) := (47294+lo)*scale12/(3*lo)+1
def Cue.tangent (u : Cue) (lo hi : ℕ) : Tangent :=
  ⟨u.μ,rat scale12 u.α,rat scale12 u.β,rat scale12 (u.slope hi),
    rat scale12 u.c,rat scale12 u.t,rat scale12 (capE lo)⟩
def Cue.box (u : Cue) (r : Ticket) (a b : ℕ) : Tray := ⟨r.x,r.y,a,b,u.A,u.B⟩
def Cue.basic (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  decide (980 ≤ lo ∧ hi ≤ 5433 ∧ 0 < r.y ∧ r.y ≤ r.x ∧ 0 < r.al ∧ 0 < r.bl ∧
    0 < u.A ∧ 0 < u.B ∧ 0 < u.β ∧ 6*r.y*r.ah < p7000 ∧
    r.ah * (r.y*u.A+28892+(2*r.y-1)*14446) < p7000 ∧ r.bh*u.B < p7000)
def Cue.cubic (u : Cue) (hi : ℕ) : Bool :=
  let lead := u.μ*u.β-scale12
  decide (scale12 ≤ u.μ*u.β ∧
    1000*(u.c*p7000*scale12+u.β*scale12)+8001*p7000*scale12^2 ≤
      1000*(2*lead*u.t*p7000+u.μ*(u.slope hi)*u.β*p7000+u.α*scale12*p7000) ∧
    1000*(lead*u.t^2+4*(u.slope hi)*scale12^2) ≤ 8001*u.α*scale12^2+2000*u.c*u.t*scale12 ∧
    u.c*u.t^2 ≤ 4*(u.slope hi)*u.α*scale12 ∧
    89*scale12^2 ≤ 40*lead*(u.α+u.slope hi) ∧
    u.β ≤ p7000*(u.α+u.slope hi) ∧
    (u.alt = true → u.slope hi ≤ u.α ∧
       10000001*scale12^2 ≤ 4000000*lead*(u.α+u.slope hi)))
def Cue.fees (u : Cue) (r : Ticket) (hi : ℕ) : Bool :=
  let d := badDegree r.x r.y
  let k := badHeight r.y r.ah r.bh
  let v := scale12-(capL hi)*d
  decide ((capL hi)*d < scale12 ∧
    ((4*scale12^2+5*scale12*v)*d+v^2)*k + (d+u.μ*p7000*r.bh)*v^2
      ≤ r.rate*10000000*v^2)
def Cue.pre (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  u.basic r lo hi && u.cubic hi && u.fees r hi
def Covered (r : Ticket) (a b : ℕ) : Prop := r.al ≤ a ∧ a ≤ r.ah ∧ r.bl ≤ b ∧ b ≤ r.bh
def Coherent (u : Cue) (r : Ticket) (lo hi : ℕ) : Prop :=
  980 ≤ lo ∧ hi ≤ 5433 ∧ 0 < r.y ∧ r.y ≤ r.x ∧ 0 < r.al ∧ 0 < r.bl ∧ 0 < u.A ∧ 0 < u.B ∧
  ∀ a b h, Covered r a b → lo ≤ h → h ≤ hi →
    Fits (u.tangent lo hi) (u.box r a b) h ∧ a*u.A < p7000 ∧ 6*r.y*a < p7000 ∧
    (let d : ℚ := badDegree r.x r.y
     let k : ℚ := badHeight r.y a b
     let t := u.tangent lo hi
     rat scale12 (capL hi)*d < 1 ∧
     t.μ*p7000*b + ((cost (rat scale12 (capL hi)*d)*d+1)*k+d) ≤ Dual.val r.rate*Census.scale)
end Iris71.Geo.Radial
end
end

/- IrisRadialCount -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def Shelf (d w : ℕ) :=
  Σ z : Fin d, Σ v : Fin (min (d-z.val) (w-2*z.val)), Fin (d-z.val-v.val)
instance (d w : ℕ) : Fintype (Shelf d w) := by unfold Shelf; infer_instance
def triRow (d w : ℕ) := ∑ v ∈ range (min d w), (d-v)
def jets (d w : ℕ) := ∑ z ∈ range d, triRow (d-z) (w-2*z)
theorem shelf_card (d w : ℕ) : Fintype.card (Shelf d w) = jets d w := by
  unfold Shelf jets triRow
  simp only [Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun z => ∑ v : Fin (min (d-z) (w-2*z)), (d-z-v.val))]
  apply sum_congr rfl
  intro z _
  rw [Fin.sum_univ_eq_sum_range (fun v => d-z-v)]
theorem triRow_formula (d w : ℕ) :
    2*triRow d w = min d w * (2*d+1-min d w) := by
  set n := min d w
  have hh : triRow d w + ∑ v ∈ range n, v = n*d := by
    unfold triRow;rw [← sum_add_distrib]
    trans ∑ _ ∈ range n, d
    · exact sum_congr rfl fun v hv => Nat.sub_add_cancel
        ((mem_range.mp hv).le.trans (min_le_left _ _))
    simp
  by_cases hn : n = 0
  · simp [triRow,← show n = min d w from rfl,hn]
  have he := sum_range_id_mul_two n
  have hx : 2*d+1-min d w+(n-1)=2*d := by omega
  change 2*triRow d w = n*(2*d+1-min d w)
  have : 2*triRow d w + n*(n-1) = n*(2*d+1-min d w)+n*(n-1) := by
    rw [← mul_add,hx,← he];nlinarith
  exact Nat.add_right_cancel this
theorem jets_next (d w : ℕ) :
    jets (d+1) w = triRow (d+1) w + jets d (w-2) := by
  unfold jets
  rw [sum_range_succ',add_comm]
  simp only [Nat.sub_zero,Nat.mul_zero]
  congr 1
  exact sum_congr rfl fun z _ => by
    rw [show d+1-(z+1)=d-z by omega,show w-2*(z+1)=w-2-2*z by omega]
def three (d : ℕ) := d*(d+1)*(d+2)
def jets6 (d w : ℕ) :=
  if 2*d ≤ w then three d
  else 3*((w+1)/2)*((w+2)/2)*(2*d+1-w)+three (w-d-1)
theorem three_step (n : ℕ) : three n = three (n-1)+3*n*(n+1) := by
  cases n with
  | zero => rfl
  | succ n => rw [Nat.add_sub_cancel];unfold three;ring
def triBody (d w : ℕ) := 3*((w+1)/2)*((w+2)/2)*(2*d+1-w)
theorem body_step (d w : ℕ) : triBody (d+1) w =
    triBody d (w-2)+3*w*(2*(d+1)+1-w) := by
  unfold triBody
  by_cases h : w ≤ 1
  · interval_cases w <;> simp <;> ring
  obtain ⟨u,hu⟩ : ∃ u, (w+1)/2=u+1 := ⟨(w+1)/2-1,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, (w+2)/2=v+1 := ⟨(w+2)/2-1,by omega⟩
  rw [hu,hv,show (w-2+1)/2=u by omega, show (w-2+2)/2=v by omega,
    show 2*d+1-(w-2)=2*(d+1)+1-w by omega,show w=u+v+1 by omega]
  ring
theorem jets6_formula (d w : ℕ) : jets6 d w = 6*jets d w := by
  induction d generalizing w with
  | zero => simp [jets6,three,jets]
  | succ d ih =>
    rw [jets_next,Nat.mul_add,show 6*triRow (d+1) w = 3*(2*triRow (d+1) w) by ring,
      triRow_formula,← ih]
    unfold jets6
    by_cases h : 2*(d+1) ≤ w
    · rw [ite_eq_left h,ite_eq_left (show 2*d ≤ w-2 by omega),min_eq_left (by omega),
        show 2*(d+1)+1-(d+1)=d+2 by omega]
      unfold three;ring
    rw [ite_eq_right h]
    by_cases hd : d = 0
    · subst d; interval_cases w <;> decide
    rw [ite_eq_right (show ¬2*d ≤ w-2 by omega)]
    change triBody (d+1) w + three _ = _ + (triBody d (w-2)+three _)
    rw [body_step]
    by_cases hw : w ≤ d+1
    · rw [min_eq_right hw,show w-(d+1)-1=0 by omega,show w-2-d-1=0 by omega]
      ring
    rw [min_eq_left (by omega)]
    obtain ⟨r,hr⟩ : ∃ r, w=d+r+2 := ⟨w-2-d,by omega⟩
    obtain ⟨t,ht⟩ : ∃ t, d=r+t := ⟨d-r,by omega⟩
    rw [show w-(d+1)-1=r by omega,show w-2-d-1=r-1 by omega,three_step r,
      show 2*(d+1)+1-w=t+1 by omega,show 2*(d+1)+1-(d+1)=d+2 by omega,hr,ht]
    ring
end Iris71.Geo.Radial
end
end

/- IrisRadialMass -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def rawMass (x y A B i j : ℕ) :=
  jets6 (88022-x*i-j) (28893-y*i-2*j) * (A-i)*(B-i)
def mass (q : Tray) (i j : ℕ) : ℚ := rawMass q.x q.y q.A q.B i j
def ShelfBox (q : Tray) (i j : ℕ) :=
  Shelf (88022-q.x*i-j) (28893-q.y*i-2*j) × Fin (q.a*(q.A-i)) × Fin (q.b*(q.B-i))
instance (q : Tray) (i j : ℕ) : Fintype (ShelfBox q i j) := by
  unfold ShelfBox; infer_instance
def toShelf (q : Tray) (i j : ℕ) (e : ↥({e | allowed q i j e} : Set Vector5)) : ShelfBox q i j := by
  have h : allowed q i j e.val := e.property
  unfold allowed at h
  refine ⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
    ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
  · rw [Nat.mul_sub];omega
  rw [Nat.mul_sub];omega
def ofShelf (q : Tray) (i j : ℕ) (z : ShelfBox q i j) : ↥({e | allowed q i j e} : Set Vector5) := by
  rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  refine ⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
  change u+v+w+q.x*i+j ≤ 88021 ∧ v+2*w+q.y*i+2*j ≤ 28892 ∧
    a+q.a*i < q.a*q.A ∧ b+q.b*i < q.b*q.B
  rw [Nat.mul_sub] at ha hb
  dsimp only at hv hu
  omega
def shelfEquiv (q : Tray) (i j : ℕ) :
    ↥({e | allowed q i j e} : Set Vector5) ≃ ShelfBox q i j where
  toFun := toShelf q i j
  invFun := ofShelf q i j
  left_inv := by
    intro e
    apply Subtype.ext
    ext k
    fin_cases k <;> rfl
  right_inv := by
    rintro ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
    rfl
theorem bin_six (q : Tray) (i j : ℕ) :
    6*finrank Ω (bin q i j) = rawMass q.x q.y q.A q.B i j*q.a*q.b := by
  let := Fintype.ofEquiv _ (shelfEquiv q i j).symm
  rw [bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
    Fintype.card_congr (shelfEquiv q i j)]
  unfold ShelfBox
  rw [Fintype.card_prod,shelf_card,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,rawMass,jets6_formula]
  ring
theorem mass_six (q : Tray) (i j : ℕ) :
    6*(finrank Ω (bin q i j):ℚ) = mass q i j*q.a*q.b := by
  unfold mass
  exact_mod_cast bin_six q i j
end Iris71.Geo.Radial
end
end

/- IrisRadialGrid -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
variable {k l : ℕ}
def first (m : ℕ → ℕ → ℚ) (i j : ℕ) := m i j - m (i+1) j
def second (m : ℕ → ℕ → ℚ) (i j : ℕ) := m i j - m i (j+1)
def cellMass (m : ℕ → ℕ → ℚ) (i j : ℕ) := first m i j - first m i (j+1)
structure Grid (m : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ i j, 0 ≤ m i j
  anti : ∀ {i j k l}, i ≤ k → j ≤ l → m k l ≤ m i j
  horizontal : ∀ {i j k l}, i ≤ k → j ≤ l → first m k l ≤ first m i j
  vertical : ∀ {i j k l}, i ≤ k → j ≤ l → second m k l ≤ second m i j
theorem bin_anti (q : Tray) (hi : i ≤ k) (hj : j ≤ l) : bin q k l ≤ bin q i j := by
  intro Q hQ
  refine mem_bin.mpr ?_
  intro e he
  obtain ⟨hx,hy,ha,hb⟩ := mem_bin.mp hQ _ he
  have hx' := Nat.mul_le_mul_left q.x hi
  have hy' := Nat.mul_le_mul_left q.y hi
  have ha' := Nat.mul_le_mul_left q.a hi
  have hb' := Nat.mul_le_mul_left q.b hi
  unfold allowed
  omega
theorem bin_next :
    MvPolynomial.X 2 * Q ∈ bin q i j ↔ Q ∈ bin q i (j+1) := by
  rw [mem_bin,mem_bin,support_X_mul,forall_mem_map]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  change allowed q i j (Finsupp.single 2 1 + e) ↔ _
  simp [allowed]
  omega
theorem strip_rank {U V U' V' : System} [Module.Finite Ω U] [Module.Finite Ω V]
    [Module.Finite Ω U'] [Module.Finite Ω V']
    (hf : F ≠ 0) (h : V ≤ U) (hu : ∀ Q, F*Q ∈ U ↔ Q ∈ U')
    (hv : ∀ Q, F*Q ∈ V ↔ Q ∈ V') :
    finrank Ω V + finrank Ω U' ≤ finrank Ω U + finrank Ω V' := by
  have he : V ⊓ times F U' = times F V' := by
    ext Q
    constructor
    · rintro ⟨hv',R',_,rfl⟩
      exact ⟨_,(hv R').mp hv',rfl⟩
    rintro ⟨R',hR,rfl⟩
    have hp := (hv R').mpr hR
    exact ⟨hp,_,(hu R').mp (h hp),rfl⟩
  have hl : V ⊔ times F U' ≤ U := by
    refine sup_le h ?_
    rintro _ ⟨R',hR,rfl⟩
    exact (hu R').mpr hR
  have hh := Submodule.finrank_sup_add_finrank_inf_eq V (times F U')
  rw [he,rank_times hf,rank_times hf] at hh
  exact hh.symm.trans_le (Nat.add_le_add_right (Submodule.finrank_mono hl) _)
theorem mass_add {s t : ℕ} (ha : 0 < q.a) (hb : 0 < q.b)
    (hr : finrank Ω (bin q i j)+finrank Ω (bin q k l) ≤
      finrank Ω (bin q s t)+finrank Ω (bin q A B)) :
    mass q i j+mass q k l ≤ mass q s t+mass q A B := by
  apply le_of_mul_le_mul_right _ (show 0 < (q.b:ℚ) by exact_mod_cast hb)
  apply le_of_mul_le_mul_right _ (show 0 < (q.a:ℚ) by exact_mod_cast ha)
  rw [mul_right_comm _ (q.b:ℚ),mul_right_comm _ (q.b:ℚ)]
  simp only [add_mul,← mass_six,← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by norm_num)
theorem mass_grid (p : PlaneLaw P F d) (ha : 0 < planeA F) (hb : 0 < planeB F) :
    Grid (mass (tray F A B)) := by
  let q := tray F A B
  have sub_le_sub_iff_add_le_add (a b c d : ℚ) : a-b ≤ c-d ↔ a+d ≤ c+b := by
    constructor <;> intro <;> linarith
  refine ⟨fun _ _ => Nat.cast_nonneg _,?_,?_,?_⟩
  · intro i j k l hi hj
    exact le_of_add_le_add_right (mass_add (q:=q) (k:=0) (l:=0) (A:=0) (B:=0) ha hb
      (Nat.add_le_add_right (Submodule.finrank_mono (bin_anti q hi hj)) _))
  · intro i j k l hi hj
    rw [first,first,sub_le_sub_iff_add_le_add]
    exact mass_add ha hb (strip_rank p.prime.ne_zero (bin_anti q hi hj)
      (fun _ => mul_bin p) (fun _ => mul_bin p))
  · intro i j k l hi hj
    rw [second,second,sub_le_sub_iff_add_le_add]
    exact mass_add ha hb (strip_rank (X_ne_zero 2) (bin_anti q hi hj)
      (fun _ => bin_next) (fun _ => bin_next))
end Iris71.Geo.Radial
end
end

/- IrisRadialGate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
abbrev Form := ℕ → ℕ → ℚ
variable {m W : Form} {k t : ℕ}
theorem grid_zero_at (q : Tray) (h : q.x*i+j ≥ 88022 ∨ q.y*i+2*j ≥ 28893 ∨
    q.A ≤ i ∨ q.B ≤ i) : mass q i j = 0 := by
  unfold mass rawMass
  rcases h with h|h|h|h
  · rw [show 88022-q.x*i-j = 0 by omega];simp [jets6,three]
  · rw [show 28893-q.y*i-2*j = 0 by omega]
    generalize 88022-q.x*i-j = l
    cases l <;> simp [jets6,three]
  · simp [Nat.sub_eq_zero_of_le h]
  simp [Nat.sub_eq_zero_of_le h]
theorem last_column (q : Tray) (i : ℕ) (hj : 14447 ≤ j) : first (mass q) i j = 0 := by
  have hf (l : ℕ) : mass q l j = 0 := grid_zero_at _ (Or.inr (Or.inl (by omega)))
  rw [first,hf,hf,sub_zero]
theorem Grid.cell_nonneg (h : Grid m) (i j : ℕ) : 0 ≤ cellMass m i j :=
  sub_nonneg.mpr (h.horizontal le_rfl (Nat.le_succ _))
theorem sum_backward (f : ℕ → ℚ) (k t : ℕ) :
    ∑ j ∈ range t, (f (k+j) - f (k+j+1)) = f k-f (k+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih,show k+t.succ=k+t+1 by omega];ring
def paid (m W : Form) (n i : ℕ) :=
  ∑ j ∈ range 14447, if (n+1:ℚ) ≤ W i j then cellMass m i j else 0
theorem paid_le (hg : Grid (mass q)) (hw : Monotone (W i))
    (hk : k = 14447 ∨ (n+1:ℚ) ≤ W i k) : first (mass q) i k ≤ paid (mass q) W n i := by
  have hp (j : ℕ) : 0 ≤ if (n+1:ℚ) ≤ W i j then cellMass (mass q) i j else 0 :=
    ite_nonneg (hg.cell_nonneg ..) le_rfl
  by_cases hl : 14447 ≤ k
  · rw [last_column q i hl]
    exact sum_nonneg (fun j _ => hp j)
  have hk' := hk.resolve_left (fun h => hl h.ge)
  have he : 14447 = k + (14447-k) := (Nat.add_sub_of_le (by omega)).symm
  unfold paid
  rw [he,sum_range_add]
  apply le_add_of_nonneg_of_le (sum_nonneg fun j _ => hp j)
  trans ∑ j ∈ range (14447-k), cellMass (mass q) i (k+j)
  · unfold cellMass
    rw [sum_backward,←he,last_column q i le_rfl,sub_zero]
  apply sum_le_sum
  intro j _
  rw [ite_eq_left (hk'.trans (hw (Nat.le_add_right _ _)))]
theorem steps_le {t : ℕ} {c w : ℚ} (hc : 0 ≤ c) (hw : 0 ≤ w) :
    (∑ n ∈ range t, if (n+1:ℚ) ≤ w then c else 0) ≤ w*c := by
  by_cases h : (t : ℚ) ≤ w
  · exact (sum_le_sum (s:=range t) (g:=fun _ => c)
      (fun _ _ => by split <;> first | exact le_rfl | exact hc)).trans (by
        rw [sum_const,card_range,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right h hc)
  cases t with
  | zero => simp;exact mul_nonneg hw hc
  | succ t =>
    rw [sum_range_succ,ite_eq_right (show ¬ (t+1:ℚ) ≤ w by simpa using h),add_zero]
    exact steps_le hc hw
def mean (m W : Form) (k : ℕ) := ∑ i ∈ range k, ∑ j ∈ range 14447, W i j * cellMass m i j
theorem payments (hg : Grid m) (hw : ∀ i < k, ∀ j, 0 ≤ W i j) :
    (∑ n ∈ range t, ∑ i ∈ range k, paid m W n i) ≤ mean m W k := by
  unfold paid mean
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [sum_comm]
  exact sum_le_sum fun j _ => steps_le (hg.cell_nonneg ..) (hw _ (mem_range.mp hi) _)
end Iris71.Geo.Radial
end
end

/- IrisRadialAverage -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
structure Placed (m : Form) (n : ℕ) : Prop extends Grid m where
  right : ∀ i j, n ≤ i → m i j = 0
  top : ∀ i j, 14447 ≤ j → m i j = 0
def flag (a b : ℕ) : Form := fun i j => if a ≤ i ∧ b ≤ j then 1 else 0
theorem sum_tail (f : ℕ → ℚ) (a n : ℕ) (ht : ∀ i, n ≤ i → f i = 0) :
    ∑ i ∈ range n, (if a ≤ i then f i-f (i+1) else 0) = f a := by
  by_cases h : a ≤ n
  · rw [← Nat.add_sub_of_le h,sum_range_add]
    have hl : ∑ i ∈ range a, (if a ≤ i then f i-f (i+1) else 0) = 0 := by
      exact sum_eq_zero fun i hi => ite_eq_right (mem_range.mp hi).not_ge
    rw [hl,zero_add,←sub_zero (f a)]
    trans ∑ i ∈ range (n-a), (f (a+i)-f (a+i+1))
    · exact sum_congr rfl fun i _ => ite_eq_left (Nat.le_add_right ..)
    rw [sum_backward,Nat.add_sub_of_le h,ht n le_rfl]
  rw [ht _ (le_of_not_ge h)]
  exact sum_eq_zero fun i hi => ite_eq_right (fun hx => h (hx.trans (mem_range.mp hi).le))
theorem Placed.flag_sum (p : Placed m n) (a b : ℕ) : mean m (flag a b) n = m a b := by
  unfold mean
  rw [← sum_tail (fun i => m i b) a n (fun i => p.right i b)]
  apply sum_congr rfl
  intro i _
  by_cases h : a ≤ i
  · rw [ite_eq_left h]
    change _ = first m i b
    rw [← sum_tail (first m i) b 14447 (fun j hj => by rw [first,p.top i j hj,p.top (i+1) j hj,sub_zero])]
    apply sum_congr rfl
    intro j _
    simp [flag,h,cellMass,ite_mul]
  simp [flag,h]
theorem Grid.mean_le (p : Grid m) (h : ∀ i < n, ∀ j < 14447, W i j ≤ V i j) :
    mean m W n ≤ mean m V n := by
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
    (h i (mem_range.mp hi) j (mem_range.mp hj)) (p.cell_nonneg i j)
theorem mean_add (m W V : Form) (n : ℕ) :
    mean m (fun i j => W i j + V i j) n = mean m W n + mean m V n := by
  simp only [mean,add_mul,sum_add_distrib]
theorem mean_mul (m W : Form) (c : ℚ) (n : ℕ) :
    mean m (fun i j => c * W i j) n = c * mean m W n := by
  simp only [mean,mul_assoc,Finset.mul_sum]
theorem mean_series (m : Form) (f : ℕ → Form) (k n : ℕ) :
    mean m (fun i j => ∑ a ∈ range k, f a i j) n = ∑ a ∈ range k, mean m (f a) n := by
  induction k with
  | zero => simp [mean]
  | succ k ih =>
    simp only [sum_range_succ]
    rw [mean_add,ih]
def series (n : ℕ) (f : ℕ → ℚ) := ∑ i ∈ range n, f (i+1)
theorem tally (i n : ℕ) (hi : i ≤ n) :
    ∑ j ∈ range n, (if j+1 ≤ i then (1:ℚ) else 0) = i := by
  rw [← Nat.add_sub_of_le hi,sum_range_add]
  have h : ∑ j ∈ range i, (if j+1 ≤ i then (1:ℚ) else 0) = ∑ _ ∈ range i, (1:ℚ) :=
    sum_congr rfl fun j hj => ite_eq_left (mem_range.mp hj)
  rw [h,sum_const,card_range,nsmul_eq_mul,mul_one]
  apply add_eq_left.mpr
  exact sum_eq_zero fun j _ => ite_eq_right (by omega)
end Iris71.Geo.Radial
end
end

/- IrisRadialColumn -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
def squareSum (n : ℕ) := n*(n-1)*(2*n-1)
def column (A B j : ℕ) := A*B*73576*squareSum (14447-j)
theorem squares6 (n : ℕ) : ∑ i ∈ range n, 6*(n-(i+1))^2 = squareSum n := by
  induction n with
  | zero => simp [squareSum]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
    cases n with
    | zero => rfl
    | succ n =>
      unfold squareSum
      rw [Nat.add_sub_cancel,Nat.add_sub_cancel,show 2*(n+1+1)-1=2*n+3 by omega,
        show 2*(n+1)-1=2*n+1 by omega]
      ring
theorem initial_jets (j : ℕ) :
    jets6 (88022-j) (28893-2*j) = 6*(14447-j)^2*73576 := by
  by_cases h : j ≤ 14446
  · rw [jets6,ite_eq_right (by omega),show (28893-2*j+1)/2=14447-j by omega,
      show (28893-2*j+2)/2=14447-j by omega,show 2*(88022-j)+1-(28893-2*j)=147152 by omega,
      show 28893-2*j-(88022-j)-1=0 by omega]
    unfold three;ring
  rw [show 28893-2*j=0 by omega,show 14447-j=0 by omega]
  cases 88022-j <;> simp [jets6,three]
theorem first_mass (q : Tray) :
    mass q 0 0 = 6*(q.A:ℚ)*q.B*15356474362984 := by
  unfold mass rawMass
  simp only [Nat.mul_zero,Nat.sub_zero]
  rw [show jets6 88022 28893 = 6*15356474362984 by decide]
  push_cast
  ring
theorem first_column (q : Tray) (k : ℕ) :
    series (14447-k) (fun j => mass q 0 (k+j)) = column q.A q.B k := by
  unfold series column
  rw [← squares6,Finset.mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  unfold mass rawMass
  simp only [Nat.mul_zero,Nat.sub_zero,initial_jets]
  simp only [← Nat.sub_sub]
  push_cast
  ring
theorem first_full (q : Tray) : series 14447 (mass q 0) = column q.A q.B 0 := by
  simpa only [Nat.sub_zero,Nat.zero_add] using first_column q 0
end Iris71.Geo.Radial
end
end

/- IrisRadialRoof -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
structure Roof where
  c : ℚ
  u : ℚ
  v : ℚ
  t : ℚ
  z : ℚ
  y : ℕ
def Roof.tail (r : Roof) (i j : ℕ) :=
  max (0:ℚ) (r.t*j - r.z*(28892-r.y*(i:ℚ)))
def Roof.value (r : Roof) (i j : ℕ) := r.c + r.u*i + r.v*j + r.tail i j
structure Stable (r : Roof) (n : ℕ) : Prop where
  c : 0 ≤ r.c
  endPt : 0 ≤ r.c+r.u*n
  v : 0 ≤ r.v
  t : 0 ≤ r.t
  z : 0 ≤ r.z
def Stops (r : Roof) (L : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i ≤ n, L i = 0 ∨ r.t*(L i) ≤ r.z*(28892-r.y*(i:ℚ))
variable {r : Roof} {L : ℕ → ℕ}
theorem Stable.mono (p : Stable r n) (i : ℕ) : Monotone (r.value i) := by
  intro a b h
  have hh : (a:ℚ) ≤ b := by exact_mod_cast h
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh p.v))
    (max_le_max le_rfl (sub_le_sub_left_or_right (mul_le_mul_of_nonneg_left hh p.t)))
  where sub_le_sub_left_or_right {a b c : ℚ} (h : a ≤ b) : a-c ≤ b-c := by linarith
theorem Stable.nonneg (p : Stable r n) (hi : i ≤ n) (j : ℕ) : 0 ≤ r.value i j := by
  refine add_nonneg (add_nonneg ?_ (mul_nonneg p.v (Nat.cast_nonneg _))) (le_max_left ..)
  rcases le_total 0 r.u with h|h
  · exact add_nonneg p.c (mul_nonneg h (Nat.cast_nonneg _))
  exact p.endPt.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left (by exact_mod_cast hi) h))
theorem Stable.baseline (p : Stable r n) (h : Stops r L n) (hj : j ≤ 14447) :
    r.tail 0 j ≤ r.t * (∑ b ∈ range (14447-L 0), flag 0 (L 0+(b+1)) i j) := by
  have he : ∑ b ∈ range (14447-L 0), flag 0 (L 0+(b+1)) i j = ((j-L 0:ℕ):ℚ) := by
    rw [← tally (j-L 0) (14447-L 0) (by omega)]
    apply sum_congr rfl
    intro b _
    have hb : L 0+(b+1) ≤ j ↔ b+1 ≤ j-L 0 := by omega
    simp [flag,hb]
  rw [he,Roof.tail,Nat.cast_zero,mul_zero,sub_zero]
  apply max_le (mul_nonneg p.t (Nat.cast_nonneg _))
  have he' : r.t*L 0 ≤ r.z*28892 := by
    rcases h 0 (Nat.zero_le _) with hl|hl
    · rw [hl,Nat.cast_zero,mul_zero];exact mul_nonneg p.z (by norm_num)
    simpa using hl
  have hj' : (j:ℚ) ≤ L 0 + ((j-L 0:ℕ):ℚ) := by exact_mod_cast (show j ≤ L 0+(j-L 0) by omega)
  linarith only [he',mul_le_mul_of_nonneg_left hj' p.t]
theorem Stable.advance (p : Stable r n) (h : Stops r L n)
    (hi : i+1 ≤ n) (j : ℕ) :
    r.tail (i+1) j ≤ r.tail i j + r.z*r.y * flag (i+1) (L (i+1)) (i+1) j := by
  have hz := mul_nonneg p.z (Nat.cast_nonneg (α:=ℚ) r.y)
  unfold Roof.tail flag
  split
  next =>
    rw [mul_one,Nat.cast_add,Nat.cast_one]
    apply max_le (add_nonneg (le_max_left ..) hz)
    linarith only [le_max_right (0:ℚ) (r.t*j-r.z*(28892-r.y*(i:ℚ)))]
  next hh =>
    rw [mul_zero,add_zero]
    have hl : j < L (i+1) := by omega
    have hd := (h (i+1) hi).resolve_left (by omega)
    have hm := mul_le_mul_of_nonneg_left (show (j:ℚ) ≤ L (i+1) by exact_mod_cast hl.le) p.t
    exact max_le (le_max_left ..) ((sub_nonpos.mpr (hm.trans hd)).trans (le_max_left ..))
theorem Stable.tails (p : Stable r n) (h : Stops r L n)
    (hi : i ≤ n) (j : ℕ) :
    r.tail i j ≤ r.tail 0 j + r.z*r.y*(∑ a ∈ range i, flag (a+1) (L (a+1)) i j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,mul_add,←add_assoc]
    refine (p.advance h hi j).trans (add_le_add ?_ le_rfl)
    have he : (∑ a ∈ range i, flag (a+1) (L (a+1)) (i+1) j) =
        ∑ a ∈ range i, flag (a+1) (L (a+1)) i j := by
      exact sum_congr rfl fun a ha => by
        have := mem_range.mp ha
        simp [flag,show a+1 ≤ i by omega,show a+1 ≤ i+1 by omega]
    rw [he]
    exact ih (by omega)
end Iris71.Geo.Radial
end
end

/- IrisRadialMoment -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
variable {r : Roof} {L : ℕ → ℕ}
def counter (r : Roof) (n : ℕ) (L : ℕ → ℕ) : Form := fun i j =>
  r.c*flag 0 0 i j +
  r.u*(∑ a ∈ range n, flag (a+1) 0 i j) +
  r.v*(∑ b ∈ range 14447, flag 0 (b+1) i j) +
  (r.t*(∑ b ∈ range (14447-L 0), flag 0 (L 0+(b+1)) i j) +
   r.z*r.y*(∑ a ∈ range n, flag (a+1) (L (a+1)) i j))
def ledger (r : Roof) (m : Form) (n : ℕ) (L : ℕ → ℕ) :=
  r.c*m 0 0 +
  r.u*series n (fun i => m i 0) +
  r.v*series 14447 (m 0) +
  (r.t*series (14447-L 0) (fun j => m 0 (L 0+j)) +
   r.z*r.y*series n (fun i => m i (L i)))
private theorem tally_column (i j m : ℕ) (hj : j ≤ m) :
    ∑ b ∈ range m, flag 0 (b+1) i j = j := by
  simpa only [flag, Nat.zero_le, true_and] using tally j m hj
theorem Stable.to_counter (p : Stable r n) (h : Stops r L n)
    (hi : i ≤ n) (hj : j ≤ 14447) : r.value i j ≤ counter r n L i j := by
  have he : ∑ a ∈ range n, flag (a+1) 0 i j = i := by
    simpa [flag] using tally _ _ hi
  have hf : ∑ b ∈ range 14447, flag 0 (b+1) i j = j := by
    exact tally_column i j _ hj
  unfold counter Roof.value
  rw [he,hf,show flag 0 0 i j = 1 by simp [flag],mul_one]
  refine add_le_add le_rfl ((p.tails h hi j).trans (add_le_add (p.baseline h hj)
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg p.z (Nat.cast_nonneg _)))))
  exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun a _ _ => by simp [flag];split <;> norm_num
theorem flags_mean (p : Placed m n) (a b : ℕ → ℕ) (k : ℕ) :
    mean m (fun i j => ∑ t ∈ range k, flag (a t) (b t) i j) n =
    ∑ t ∈ range k, m (a t) (b t) := by
  rw [mean_series m (fun t => flag (a t) (b t))]
  exact sum_congr rfl (fun t _ => p.flag_sum ..)
theorem Stable.to_ledger (p : Stable r n) (h : Stops r L n)
    (g : Placed m n) : mean m r.value n ≤ ledger r m n L := by
  refine (g.mean_le (fun i hi j hj => p.to_counter h hi.le hj.le)).trans_eq ?_
  unfold counter ledger series
  simp only [mean_add,mean_mul,flags_mean g,g.flag_sum]
end Iris71.Geo.Radial
end
end

/- IrisAxisPitch -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
def denRoof := 2*scale12^2
structure Pitch where
  c : ℕ
  u : ℕ
  v : ℕ
  t : ℕ
  z : ℕ
  y : ℕ
def Cue.pitch (u : Cue) (r : Ticket) (lo hi : ℕ) : Pitch :=
  let x := r.x
  let y := r.y
  let e := capE lo
  let d := 2*x*y-y^2
  let α := u.slope hi + u.α
  let z := e*(α*(d-x)+u.β*(2*y-1))
  let c := 2*e*(α*(y*88021+(x-y)*28892)+u.β*(y*u.B+28893))
  let b := 2*e*(α*d+2*u.β*y)
  let v₀ := denRoof-2*e*(α*(2*x-y)+2*u.β)
  let v := max v₀ (2*z)
  ⟨c,b,v,1,0,y⟩
def Pitch.roof (d : Pitch) : Roof :=
  ⟨d.c,(denRoof:ℚ)-d.u,d.v,d.t,d.z,d.y⟩
def Pitch.stop (d : Pitch) (i : ℕ) := d.z*(28892-d.y*i)/d.t
def Pitch.good (d : Pitch) (q : Tray) (p k : ℕ) : Bool :=
  let n := p*k
  decide (0 < d.t ∧ 3 ≤ p ∧ p%2=1 ∧ d.u*n ≤ d.c+denRoof*n ∧
    (88022 ≤ q.x*n ∨ 28893 ≤ q.y*n ∨ q.A ≤ n ∨ q.B ≤ n))
def ink (q : Tray) : ℕ → ℕ → ℕ := rawMass q.x q.y q.A q.B
def flatUnits (q : Tray) (p l : ℕ) (up : Bool) : ℕ :=
  if up then 2*((p-1)*ink q l 0+(p+1)*ink q (l+p) 0)
  else 4*p*ink q (l+(p+1)/2) 0
def diagUnits (q : Tray) (p l a b : ℕ) : ℕ :=
  (p-2)*ink q l a+(p+2)*ink q (l+p) b+p*(ink q l b+ink q (l+p) a)
def Pitch.flat (d : Pitch) (q : Tray) (p k : ℕ) :=
  sumN k fun i => flatUnits q p (p*i) (decide (d.u ≤ denRoof))
def Pitch.diag (d : Pitch) (q : Tray) (p k : ℕ) :=
  sumN k fun i =>
    let l := p*i
    let j := d.stop (l+p)
    diagUnits q p l (if j = 0 then 0 else d.stop l-1) (j-1)
def wall (q : Tray) := 6*q.A*q.B*15356474362984
def Pitch.units (d : Pitch) (q : Tray) (p k : ℕ) :=
  4*d.c*wall q + denRoof*d.flat q p k +
  4*d.v*column q.A q.B 0 + 4*d.t*column q.A q.B (d.stop 0) +
  d.z*d.y*d.diag q p k - d.u*d.flat q p k
def costCheck (lo A B cap wall : ℕ) : Bool :=
  let w := 4*denRoof*88021*wall
  decide (3*100000000*lo*A*B*cap + w*(16274992000*A*B + 12814346*88021*lo*(A+B))
    < w*(57711357*lo*A*B))
def Cue.test (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  let q := u.box r r.al r.bl
  let d := u.pitch r lo hi
  u.pre r lo hi && d.good q u.step u.num &&
    costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)
def easyCheck (r : Ticket) : Bool :=
  decide (251*Dual.unit ≤ r.rate) ||
  decide (r.x = 4 ∧ r.y = 1 ∧ r.bh ≤ 30 ∧
    342500*(2130706433*r.bh+30100) ≤ r.rate*10000000) ||
  decide (3 ≤ r.y ∧ 0 < tinyFee r.x r.y ∧
    402820*(2130706433*r.bh+30100) ≤ r.rate*10000000)
def checkBook (v : Book) (w : ℕ → Cue) (lo hi i : ℕ) : Bool :=
  let r := v.row i
  easyCheck r || (w i).test r lo hi
end Iris71.Geo.Radial
end
end

/- IrisRadialConvex -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
variable {f : ℕ → ℚ} {l p : ℕ}
def ConvexSeq (f : ℕ → ℚ) := Antitone (fun i => f i - f (i+1))
theorem ConvexSeq.lower (h : ConvexSeq f) (i j : ℕ) :
    f i + ((i:ℚ)-j)*(f i - f (i+1)) ≤ f j := by
  rcases le_total i j with h₁|h₁
  · have hh : ∑ s ∈ range (j-i), (f (i+s)-f (i+s+1)) ≤
        ∑ _ ∈ range (j-i), (f i-f (i+1)) :=
      sum_le_sum fun s _ => h (Nat.le_add_right ..)
    rw [sum_backward,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
    linarith only [hh]
  have hh : ∑ _ ∈ range (i-j), (f i-f (i+1)) ≤
      ∑ s ∈ range (i-j), (f (j+s)-f (j+s+1)) :=
    sum_le_sum fun s hs => h (show j+s ≤ i from by have := mem_range.mp hs;omega)
  rw [sum_backward,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
  linarith only [hh]
theorem ConvexSeq.chord (h : ConvexSeq f) (ha : Antitone f) (hk : k ≤ p)
    (hh : ((p:ℚ)-k)*i + (k:ℚ)*j ≤ (p:ℚ)*l) :
    (p:ℚ)*f l ≤ ((p:ℚ)-k)*f i + (k:ℚ)*f j := by
  have ht := sub_nonneg.mpr (show (k:ℚ) ≤ p by exact_mod_cast hk)
  have h₁ := mul_le_mul_of_nonneg_left (h.lower l i) ht
  have h₂ := mul_le_mul_of_nonneg_left (h.lower l j) (Nat.cast_nonneg (α:=ℚ) k)
  have h₃ := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (ha (Nat.le_succ l)))
  linarith only [h₁,h₂,h₃]
theorem Grid.xconvex (g : Grid m) (j : ℕ) : ConvexSeq (fun i => m i j) :=
  fun _ _ hi => g.horizontal hi le_rfl
theorem Grid.yconvex (g : Grid m) (i : ℕ) : ConvexSeq (m i) :=
  fun _ _ hj => g.vertical le_rfl hj
theorem Grid.cross (g : Grid m) (l p : ℕ) (h : b ≤ a) :
    0 ≤ m l b + m (l+p) a - m l a - m (l+p) b := by
  have hh : ∑ k ∈ range p, (m (l+k) a - m (l+k+1) a) ≤
      ∑ k ∈ range p, (m (l+k) b - m (l+k+1) b) :=
    sum_le_sum fun _ _ => g.horizontal le_rfl h
  rw [sum_backward (fun i => m i a),sum_backward (fun i => m i b)] at hh
  linarith only [hh]
theorem Grid.line_bound (g : Grid m) (l : ℕ) (hk : k ≤ p) (j : ℕ) :
    (p:ℚ)*m (l+k) j ≤ ((p:ℚ)-k)*m l j + (k:ℚ)*m (l+p) j := by
  apply (g.xconvex j).chord (fun i k hi => g.anti hi le_rfl) hk
  push_cast;exact le_of_eq (by ring)
theorem Grid.diagonal (g : Grid m) (hp : 0 < p) (hk : k ≤ p)
    (l : ℕ) (hab : b ≤ a) (hj : ((p:ℚ)-k)*a + (k:ℚ)*b ≤ (p:ℚ)*j) :
    4*(p:ℚ)*m (l+k) j ≤ 4*((p:ℚ)-k)*m l a + 4*(k:ℚ)*m (l+p) b +
      p*(m l b + m (l+p) a - m l a - m (l+p) b) := by
  have h₁ := g.line_bound l hk j
  have h₂ (i : ℕ) := (g.yconvex i).chord (fun a b ha => g.anti le_rfl ha) hk hj
  have ht := sub_nonneg.mpr (show (k:ℚ) ≤ p by exact_mod_cast hk)
  have he := mul_nonneg (sq_nonneg ((p:ℚ)-2*k)) (g.cross l p hab)
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℚ) by exact_mod_cast hp)
  linarith only [he,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) p),
    mul_le_mul_of_nonneg_left (h₂ l) ht,mul_le_mul_of_nonneg_left (h₂ (l+p)) (Nat.cast_nonneg (α:=ℚ) k)]
end Iris71.Geo.Radial
end
end

/- IrisRadialPanel -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
variable {f : ℕ → ℚ} {l p : ℕ}
theorem sum_inc (p : ℕ) : 2*(∑ i ∈ range p, ((i+1:ℕ):ℚ)) = (p:ℚ)*(p+1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    linarith only [ih]
def segment (f : ℕ → ℚ) (l p : ℕ) := ∑ i ∈ range p, f (l+(i+1))
theorem segment_le (hp : 0 < p) {a b c : ℚ}
    (hs : ∀ k, 1 ≤ k → k ≤ p → 4*(p:ℚ)*f (l+k) ≤
        4*((p:ℚ)-k)*a + 4*(k:ℚ)*b + p*c) :
    4*segment f l p ≤ 2*(((p:ℚ)-1)*a + (p+1)*b) + p*c := by
  have h := sum_le_sum (s:=range p) fun i hi => hs (i+1) (Nat.succ_pos _) (mem_range.mp hi)
  simp only [← Finset.mul_sum,sum_add_distrib,← Finset.sum_mul,sum_sub_distrib,
    sum_const,card_range,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < p by exact_mod_cast hp)
  unfold segment
  linarith only [h,congrArg (· * a) (sum_inc p),congrArg (· * b) (sum_inc p)]
theorem flat_segment (g : Grid m) (hp : 0 < p) (l : ℕ) :
    4*segment (fun i => m i 0) l p ≤
      2*(((p:ℚ)-1)*m l 0 + (p+1)*m (l+p) 0) := by
  refine (segment_le (a:=m l 0) (b:=m (l+p) 0) (c:=0) hp ?_).trans_eq (by ring)
  intro k _ hk
  linarith only [g.line_bound l hk 0]
theorem low_segment (h : ConvexSeq f) (hp : p % 2 = 1) (l : ℕ) :
    4*p*f (l+(p+1)/2) ≤ 4*segment f l p := by
  let c := l+(p+1)/2
  have hs := sum_le_sum (s:=range p) fun i _ => h.lower c (l+(i+1))
  simp only [sum_add_distrib,← Finset.sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hs
  have ht : (∑ i ∈ range p, ((l+(i+1):ℕ):ℚ)) = (p:ℚ)*c := by
    have he : 2*c=2*l+(p+1) := by unfold c;omega
    have he' : 2*(c:ℚ) = 2*l+(p+1) := by exact_mod_cast he
    simp only [Nat.cast_add l,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    linarith only [sum_inc p,congrArg (· * (p:ℚ)) he']
  rw [ht,sub_self,zero_mul,add_zero] at hs
  change 4*(p:ℚ)*f c ≤ _
  unfold segment
  linarith only [hs]
theorem diagonal_segment (g : Grid m) (hp : 0 < p) (hab : b ≤ a) {L : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ k → k ≤ p → ((p:ℚ)-k)*a + (k:ℚ)*b ≤ (p:ℚ)*L (l+k)) :
    4*segment (fun i => m i (L i)) l p ≤
      ((p:ℚ)-2)*m l a + (p+2)*m (l+p) b + p*(m l b+m (l+p) a) := by
  refine (segment_le (a:=m l a) (b:=m (l+p) b)
    (c:=m l b + m (l+p) a - m l a - m (l+p) b) hp ?_).trans_eq (by ring)
  intro k hk hk'
  exact g.diagonal hp hk' l hab (hj k hk hk')
theorem total_segments (f : ℕ → ℚ) (p n : ℕ) :
    ∑ j ∈ range n, segment f (p*j) p = series (p*n) f := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,series,series,sum_range_add]
    simp only [segment,Nat.add_assoc]
end Iris71.Geo.Radial
end
end

/- IrisAxisStop -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
theorem Pitch.stable (h : d.good q p n = true) : Stable d.roof (p*n) := by
  obtain ⟨_,_,_,he,_⟩ := of_decide_eq_true h
  refine ⟨Nat.cast_nonneg _,?_,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _⟩
  have h' := Nat.cast_le (α:=ℚ) |>.mpr he
  simp only [roof,Nat.cast_mul,Nat.cast_add] at h' ⊢
  linarith only [h']
theorem Pitch.stop_anti (d : Pitch) : Antitone d.stop := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
    (Nat.mul_le_mul_left d.y h) _))
theorem Pitch.stop_cap (h : d.stop i ≠ 0) : d.y*i ≤ 28892 := by
  by_contra! hh
  exact h (by simp [stop,Nat.sub_eq_zero_of_le hh.le])
theorem Pitch.left_stop (hi : d.y*i ≤ 28892) :
    (d.t:ℚ)*d.stop i ≤ d.z*(28892-d.y*(i:ℚ)) := by
  have h : d.t*d.stop i ≤ d.z*(28892-d.y*i) := Nat.mul_div_le _ _
  have hh := Nat.cast_le (α:=ℚ) |>.mpr h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat] at hh
  exact hh
theorem Pitch.stops (d : Pitch) (n : ℕ) : Stops d.roof d.stop n := by
  intro i _
  by_cases h : d.stop i = 0
  · exact .inl h
  exact .inr (left_stop (stop_cap h))
theorem Pitch.right_stop (ht : 0 < d.t) (hi : d.y*i ≤ 28892) :
    d.z*(28892-d.y*(i:ℚ)) ≤ (d.t:ℚ)*(d.stop i+1) := by
  have h : d.z*(28892-d.y*i) < (d.stop i+1)*d.t :=
    (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
  have hh := Nat.cast_le (α:=ℚ) |>.mpr h.le
  rw [Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,mul_comm (d.stop i+1:ℚ)] at hh
  exact hh
theorem Pitch.chord (ht : 0 < d.t) (l : ℕ) (hk : k ≤ p) :
    ((p:ℚ)-k)*((if d.stop (l+p) = 0 then 0 else d.stop l-1:ℕ):ℚ) +
    (k:ℚ)*((d.stop (l+p)-1:ℕ):ℚ) ≤ (p:ℚ)*d.stop (l+k) := by
  by_cases h : d.stop (l+p) = 0
  · simp [h];positivity
  have hp := stop_cap h
  have hl := (Nat.mul_le_mul_left d.y (Nat.le_add_right l p)).trans hp
  have hs := (Nat.mul_le_mul_left d.y (Nat.add_le_add_left hk l)).trans hp
  have ha : 1 ≤ d.stop (l+p) := Nat.pos_of_ne_zero h
  have hb := ha.trans (d.stop_anti (Nat.le_add_right l p))
  rw [ite_eq_right h,Nat.cast_sub hb,Nat.cast_sub ha,Nat.cast_one]
  have he := sub_nonneg.mpr (show (k:ℚ) ≤ p by exact_mod_cast hk)
  have h₁ := mul_le_mul_of_nonneg_left (left_stop hl) he
  have h₂ := mul_le_mul_of_nonneg_left (left_stop hp) (Nat.cast_nonneg (α:=ℚ) k)
  have h₃ := mul_le_mul_of_nonneg_left (right_stop ht hs) (Nat.cast_nonneg (α:=ℚ) p)
  apply le_of_mul_le_mul_left _ (show 0 < (d.t:ℚ) by exact_mod_cast ht)
  rw [Nat.cast_add l p] at h₂
  rw [Nat.cast_add l k] at h₃
  linarith only [h₁,h₂,h₃]
end Iris71.Geo.Radial
end
end

/- IrisAxisArea -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
theorem Pitch.placed (h : d.good q p n = true) (g : Grid (mass q)) :
    Placed (mass q) (p*n) := by
  obtain ⟨_,_,_,_,hz⟩ := of_decide_eq_true h
  refine ⟨g,?_,fun i j hj => grid_zero_at _ (Or.inr (Or.inl (by omega)))⟩
  intro i j hi
  have he : mass q (p*n) 0 = 0 := grid_zero_at _ (by simpa using hz)
  exact le_antisymm ((g.anti hi (Nat.zero_le j)).trans_eq he) (g.nonneg ..)
theorem Pitch.flat_segment (h : d.good q p n = true) (g : Grid (mass q)) (l : ℕ) :
    d.roof.u*(4*segment (fun i => mass q i 0) l p) ≤
      d.roof.u * flatUnits q p l (decide (d.u ≤ denRoof)) := by
  obtain ⟨_,hp,hp',_,_⟩ := of_decide_eq_true h
  by_cases hd : d.u ≤ denRoof
  · have hs : 0 ≤ d.roof.u := sub_nonneg.mpr (by exact_mod_cast hd)
    apply mul_le_mul_of_nonneg_left _ hs
    have hh := Radial.flat_segment g (by omega : 0 < p) l
    simp only [flatUnits,decide_eq_true hd,ite_true,Nat.cast_mul,Nat.cast_add,Nat.cast_sub
      (show 1 ≤ p by omega),Nat.cast_one,Nat.cast_ofNat]
    exact hh
  have hs : d.roof.u ≤ 0 := sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hd))
  apply mul_le_mul_of_nonpos_left _ hs
  have hh := low_segment (g.xconvex 0) hp' l
  simp only [flatUnits,decide_eq_false hd,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_ofNat]
  exact hh
theorem Pitch.flat_sum (h : d.good q p n = true) (g : Grid (mass q)) :
    d.roof.u*(4*series (p*n) (fun i => mass q i 0)) ≤ d.roof.u*d.flat q p n := by
  have hh := sum_le_sum (s:=range n) fun i _ => flat_segment h g (p*i)
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,total_segments] at hh
  rw [flat,sumN_eq,Nat.cast_sum]
  exact hh
theorem Pitch.diag_segment (h : d.good q p n = true) (g : Grid (mass q)) (l : ℕ) :
    4*segment (fun i => mass q i (d.stop i)) l p ≤
      diagUnits q p l (if d.stop (l+p)=0 then 0 else d.stop l-1) (d.stop (l+p)-1) := by
  obtain ⟨ht,hp,_,_,_⟩ := of_decide_eq_true h
  have hl : d.stop (l+p)-1 ≤ if d.stop (l+p)=0 then 0 else d.stop l-1 := by
    have he := d.stop_anti (Nat.le_add_right l p)
    split <;> omega
  have hh := diagonal_segment (L:=d.stop) (l:=l) g (by omega : 0 < p) hl
    (fun k _ hk => chord ht l hk)
  rw [diagUnits]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 2 ≤ p by omega),Nat.cast_ofNat]
  exact hh
theorem Pitch.diag_sum (h : d.good q p n = true) (g : Grid (mass q)) :
    4*series (p*n) (fun i => mass q i (d.stop i)) ≤ d.diag q p n := by
  rw [diag,sumN_eq,Nat.cast_sum,← total_segments,Finset.mul_sum]
  exact sum_le_sum fun i _ => diag_segment h g (p*i)
end Iris71.Geo.Radial
end
end

/- IrisAxisMean -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
theorem nat_sub_up (a b : ℕ) : (a:ℚ)-b ≤ ((a-b:ℕ):ℚ) := by
  rcases le_total a b with h|h
  · exact (sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (Nat.cast_nonneg _)
  rw [Nat.cast_sub h]
theorem Pitch.mean_bound (h : d.good q p n = true) (g : Grid (mass q)) :
    4*mean (mass q) d.roof.value (p*n) ≤ d.units q p n := by
  have hm := (stable h).to_ledger (d.stops _) (placed h g)
  have hi := flat_sum h g
  have hj := mul_le_mul_of_nonneg_left (diag_sum h g)
    (show (0:ℚ) ≤ d.z*(d.y:ℚ) by positivity)
  unfold units
  apply le_trans _ (nat_sub_up _ _)
  refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℚ) ≤ 4)).trans ?_
  rw [ledger,first_mass,first_full,first_column]
  unfold wall
  simp only [roof,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hi ⊢
  linarith only [hi,hj]
end Iris71.Geo.Radial
end
end

/- IrisAxisLine -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
def Cue.origin (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  2*capE lo*((u.slope hi+u.α)*(r.y*88021+(r.x-r.y)*28892)+u.β*(r.y*u.B+28893))
def Cue.horiz (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  2*capE lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2)+2*u.β*r.y)
def Cue.vert (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  2*capE lo*((u.slope hi+u.α)*(2*r.x-r.y)+2*u.β)
def Cue.bend (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  capE lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2-r.x)+u.β*(2*r.y-1))
theorem area_width {x y : ℕ} (hy : 0 < y) (hxy : y ≤ x) : y^2+x ≤ 2*x*y := by
  nlinarith only [Nat.mul_le_mul_right y hxy,Nat.mul_le_mul_left x hy]
theorem Cue.line (u : Cue) (lo hi a b i j τ : ℕ) (hy : 0 < r.y) (hxy : r.y ≤ r.x) :
    (denRoof:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ =
      u.origin r lo hi + ((denRoof:ℚ)-u.horiz r lo hi)*i +
      ((denRoof:ℚ)-u.vert r lo hi)*j + 2*u.bend r lo hi*((τ:ℚ)-j) := by
  have h₀ := area_width hy hxy
  have h₁ : r.y^2 ≤ 2*r.x*r.y := by omega
  have h₂ : r.x ≤ 2*r.x*r.y-r.y^2 := by omega
  have h₃ : r.y ≤ 2*r.x := by omega
  have h₄ : 1 ≤ 2*r.y := by omega
  unfold origin horiz vert bend denRoof
  simp only [tangent,envelope,box,rat,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h₁,
    Nat.cast_sub h₂,Nat.cast_sub h₃,Nat.cast_sub h₄,Nat.cast_sub hxy,Nat.cast_one,Nat.cast_ofNat]
  have hs : (scale12:ℚ) ≠ 0 := by norm_num [scale12]
  field_simp
  ring
end Iris71.Geo.Radial
end
end

/- IrisAxisRise -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
/- A vertical polynomial of degree τ has root multiplicity j ≤ τ.
The two nonnegative lengths j and τ-j pay the two slopes separately. -/
theorem pitch_rise (a b c z y i j τ : ℕ) (hj : j ≤ τ) :
    let v := max (denRoof-c) (2*z)
    let d : Pitch := ⟨a,b,v,1,0,y⟩
    (a:ℚ)+((denRoof:ℚ)-b)*i+((denRoof:ℚ)-c)*j+(2*(z:ℚ))*((τ:ℚ)-j)
       ≤ d.roof.value i τ := by
  intro v d
  have ha : (denRoof:ℚ)-c ≤ v :=
    (nat_sub_up _ _).trans (by exact_mod_cast (le_max_left (denRoof-c) (2*z)))
  have hb : 2*(z:ℚ) ≤ v := by exact_mod_cast (le_max_right (denRoof-c) (2*z))
  have hc : (j:ℚ) ≤ τ := by exact_mod_cast hj
  have htail : 0 ≤ d.roof.tail i τ := le_max_left ..
  have hv : ((denRoof:ℚ)-c)*j+2*(z:ℚ)*((τ:ℚ)-j) ≤ v*(τ:ℚ) := by
    linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℚ) j),
      mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hc)]
  change _ ≤ (a:ℚ)+((denRoof:ℚ)-b)*i+(v:ℚ)*τ+d.roof.tail i τ
  linarith only [hv,htail]
theorem Cue.rise (u : Cue) (lo hi a b i j τ : ℕ) (hj : j ≤ τ) (hy : 0 < r.y) (hxy : r.y ≤ r.x) :
    (denRoof:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ ≤
      (u.pitch r lo hi).roof.value i τ := by
  rw [u.line lo hi a b i j τ hy hxy]
  exact pitch_rise (u.origin r lo hi) (u.horiz r lo hi) (u.vert r lo hi)
    (u.bend r lo hi) r.y i j τ hj
end Iris71.Geo.Radial
end
end

/- IrisAxisDensity -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
def density (h a b : ℕ) : ℚ :=
  57711357/100000000 - 162749920/(1000000*h) -
    (12814346/100000000)*(88021/a+88021/b)
theorem density_compare {A B c w : ℕ} (hl : 0 < lo) (ha : 0 < A) (hb : 0 < B)
    (hc : costCheck lo A B c w = true) :
    3*(c:ℚ) < 4*denRoof*88021*(w:ℚ)*density lo A B := by
  have hx := Nat.cast_lt (α:=ℚ) |>.mpr (of_decide_eq_true hc)
  push_cast at hx
  unfold density
  have hl' : 0 < (lo:ℚ) := by exact_mod_cast hl
  have ha' : 0 < (A:ℚ) := by exact_mod_cast ha
  have hb' : 0 < (B:ℚ) := by exact_mod_cast hb
  field_simp
  linarith only [hx]
theorem density_mono {A B : ℕ} (hl : 0 < lo) (ha : 0 < A) (hb : 0 < B)
    (hh : lo ≤ h) (ha' : A ≤ a) (hb' : B ≤ b) : density lo A B ≤ density h a b := by
  refine sub_le_sub (sub_le_sub le_rfl ?_) (mul_le_mul_of_nonneg_left
    (add_le_add ?_ ?_) (by norm_num))
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by norm_num))
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast ha')
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hb')
theorem denRoof_pos : 0 < (denRoof:ℚ) := by norm_num [denRoof,scale12]
theorem Pitch.deficit {a b : ℕ}
    (he : d.good q p n = true) (hg : Grid (mass q))
    (hl : 0 < lo) (ha : 0 < a) (hb : 0 < b)
    (hc : costCheck lo a b (d.units q p n) (wall q) = true)
    (htt : lo ≤ h) (ha' : a ≤ q.a*q.A) (hb' : b ≤ q.b*q.B) :
    mean (mass q) (fun i j => (3*h:ℚ)/denRoof*d.roof.value i j) (p*n) <
      density h (q.a*q.A) (q.b*q.B)*h*88021*wall q := by
  have hh := density_compare hl ha hb hc
  have hm := d.mean_bound he hg
  have ht := density_mono hl ha hb htt ha' hb'
  have hw := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (4:ℚ)*denRoof*88021*wall q by positivity)
  have hf : 3*mean (mass q) d.roof.value (p*n) <
      (denRoof:ℚ)*88021*wall q*density h (q.a*q.A) (q.b*q.B) := by
    linarith only [hh,hm,hw]
  rw [mean_mul,div_mul_eq_mul_div]
  apply (div_lt_iff₀ denRoof_pos).mpr
  linarith only [mul_lt_mul_of_pos_left hf (show 0 < (h:ℚ) by exact_mod_cast hl.trans_le htt)]
end Iris71.Geo.Radial
end
end

/- IrisRadialFilter -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
variable {m W : Form} {k : ℕ}
theorem Law.paid_step (p : Law F J N D G) (l : PlaneLaw P F d)
    (hu : U ≤ bin (tray F A B) 0 0)
    (hg : Grid (mass (tray F A B))) (hw : Monotone (W i))
    (ho : ∀ Q ∈ successive U F i, ¬F ∣ Q → (n+1:ℚ) ≤ W i ((vertical F Q).natDegree)) :
    6*((finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1))) ≤
      paid (mass (tray F A B)) W n i * planeA F * planeB F := by
  obtain ⟨k,hk,hg'⟩ : ∃ k, (k = 14447 ∨ (n+1:ℚ) ≤ W i k) ∧
      ∀ Q ∈ successive U F i, ¬F ∣ Q → k ≤ (vertical F Q).natDegree := by
    by_cases hx : ∃ k, (n+1:ℚ) ≤ W i k
    · exact ⟨Nat.find hx,Or.inr (Nat.find_spec hx),fun Q hQ hn => Nat.find_min' hx (ho Q hQ hn)⟩
    exact ⟨14447,Or.inl rfl,fun Q hQ hn => (hx ⟨_,ho Q hQ hn⟩).elim⟩
  let q := tray F A B
  have hh : 6*((finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1))) ≤
      6*(finrank Ω (bin q i k):ℚ)-6*(finrank Ω (bin q (i+1) k):ℚ) := by
    have h := Nat.cast_le (α:=ℚ) |>.mpr (p.success_rank l hu hg')
    rw [Nat.cast_add,Nat.cast_add] at h
    change _ ≤ 6*(finrank Ω (bin (tray F A B) i k):ℚ)-6*(finrank Ω (bin (tray F A B) (i+1) k):ℚ)
    linarith only [h]
  rw [mass_six,mass_six,← sub_mul,← sub_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (paid_le hg hw hk) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
theorem Law.paid_all (p : Law F J N D G) (l : PlaneLaw P F d)
    (hu : U ≤ bin (tray F A B) 0 0)
    (hg : Grid (mass (tray F A B))) (hw : ∀ i < k, Monotone (W i))
    (ht : mass (tray F A B) k 0 = 0)
    (ho : ∀ i < k, ∀ Q ∈ successive U F i, ¬F ∣ Q → (n+1:ℚ) ≤ W i ((vertical F Q).natDegree)) :
    6*(finrank Ω U:ℚ) ≤ (∑ i ∈ range k, paid (mass (tray F A B)) W n i) * planeA F * planeB F := by
  have hr := sum_le_sum (s:=range k) (fun i hi => p.paid_step l hu hg
    (hw i (mem_range.mp hi)) (ho i (mem_range.mp hi)))
  have h₁ := mass_six (tray F A B) k 0
  rw [ht,zero_mul,zero_mul] at h₁
  have hn := Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono (success_le l hu k))
  have hz : (finrank Ω (successive U F k):ℚ) = 0 :=
    le_antisymm (by linarith only [h₁,hn]) (Nat.cast_nonneg _)
  let f (j : ℕ) := (finrank Ω (successive U F j):ℚ)
  have hb := sum_backward f 0 k
  have hzx27 : f k = 0 := hz
  have hf : f 0 = (finrank Ω U : ℚ) := by unfold f; rw [success_zero]
  simp only [zero_add,hzx27,hf,sub_zero] at hb
  rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.sum_mul] at hr
  rw [← hb]
  exact hr
theorem Law.integrate (p : Law F J N D G) (l : PlaneLaw P F d)
    (ha : 0 < planeA F) (hb : 0 < planeB F) {V : ℕ → System}
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (hw : ∀ i < k, Monotone (W i)) (hw' : ∀ i < k, ∀ j, 0 ≤ W i j)
    (ht : mass (tray F A B) k 0 = 0)
    (ho : ∀ n, ∀ i < k, ∀ Q ∈ successive (V n) F i, ¬F ∣ Q →
      (n+1:ℚ) ≤ W i ((vertical F Q).natDegree)) (t : ℕ) :
    6*(∑ n ∈ range t, (finrank Ω (V n):ℚ)) ≤ mean (mass (tray F A B)) W k * planeA F * planeB F := by
  have hg := mass_grid (A:=A) (B:=B) l ha hb
  rw [Finset.mul_sum]
  refine (sum_le_sum (s:=range t) (fun n _ => p.paid_all l (hu n) hg hw ht (ho n))).trans ?_
  rw [← Finset.sum_mul,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (payments hg hw') (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
end Iris71.Geo.Radial
end
end

/- IrisAxisVolume -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {F J D N : R} {G : Root F} {H : Raw} {A B n : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {q : Tray} {d : Pitch}
theorem layer_bin (ha : 0 < q.a*q.A) (hb : 0 < q.b*q.B) (n : ℕ) :
    layers g s t h (q.a*q.A) (q.b*q.B) n ≤ bin q 0 0 := by
  intro Q hQ
  apply mem_bin.mpr
  intro e he
  have hb' := sections_le slots ![q.a*q.A-1,q.b*q.B-1] (marks5 g s t)
    (loadWeights (47294+h) (3*h)) (n+1) hQ
  rw [boxSpace,MvPolynomial.mem_restrictSupport_iff] at hb'
  obtain ⟨hx,hy,hs⟩ := hb' he
  have hs₀ : e 3 ≤ q.a*q.A-1 := hs 0
  have hs₁ : e 4 ≤ q.b*q.B-1 := hs 1
  simp only [allowed,Nat.mul_zero,Nat.add_zero]
  exact ⟨hx,hy,by omega,by omega⟩
def layerRank (g : Decoders) (s : K) (t : Finset K) (h : ℕ) (q : Tray) :=
  ∑ n ∈ range (horizon h), (finrank Ω (layers g s t h (q.a*q.A) (q.b*q.B) n):ℚ)
theorem layer_lower (sp : SupplyPrice7101) (pk : Packet g s t h) (hl : 980 ≤ h) (hh : h ≤ 5433)
    (ha : 0 < q.a*q.A) (ha' : q.a*q.A < p7000)
    (hb : 0 < q.b*q.B) (hb' : q.b*q.B < p7000) :
    density h (q.a*q.A) (q.b*q.B)*h*88021*wall q*q.a*q.b ≤ 6*layerRank g s t h q := by
  have he := sp pk hl hh ha ha' hb hb'
  change density h (q.a*q.A) (q.b*q.B)*(h*88021)*(((q.a*q.A:ℕ):ℚ)*((q.b*q.B:ℕ):ℚ)*15356474362984)
    ≤ layerRank g s t h q at he
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℚ) ≤ 6))
  unfold wall
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  ring
def load (d : Pitch) (h : ℕ) : Form := fun i j => (3*h:ℚ)/denRoof*d.roof.value i j
theorem Law.layer_upper (p : Law F J N D G) (l : PlaneLaw P F 1)
    (ha : 0 < planeA F) (hb : 0 < planeB F) (hA : 0 < A) (hB : 0 < B)
    (hd : d.good (tray F A B) u.step u.num = true)
    (hu : ∀ n i, ∀ Q ∈ successive (layers g s t h (planeA F*A) (planeB F*B) n) F i,
       ¬ F ∣ Q → (n+1:ℚ) ≤ load d h i ((vertical F Q).natDegree)) :
    6*layerRank g s t h (tray F A B) ≤
      mean (mass (tray F A B)) (load d h) (u.step*u.num) * planeA F * planeB F := by
  have he := Pitch.stable hd
  have hh := Pitch.placed hd (mass_grid l ha hb)
  have hn : (0:ℚ) ≤ (3*h:ℚ)/denRoof := div_nonneg (by positivity) denRoof_pos.le
  exact p.integrate l ha hb (layer_bin (q:=tray F A B) (Nat.mul_pos ha hA) (Nat.mul_pos hb hB))
    (fun i _ j k hj => mul_le_mul_of_nonneg_left (he.mono i hj) hn)
    (fun i hi j => mul_nonneg hn (he.nonneg hi.le j))
    (hh.right _ 0 le_rfl) (fun n i _ => hu n i) (horizon h)
end Iris71.Geo.Radial
end
end
end
