-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky101
import ProximityPrize.SubmissionLower.Sky096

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
set_option Elab.async true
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
    Iris71.Certificate.entry 35 0x5ba463600359a03b5461d60765cc3ac0ecb987581d973032b97176e918d800d2e44b3b987581d9730eb03b2e61d60765cc0cae5c5dba4636003426240cc61b560b04c36ac160986d582c13032b97176e918d80101a2c7db17e8bc86c2e3c1d0085c783a010b8f0740216cc0bbb7b748c6c005e807ae64b8f07402171e0e8042e3c1d0085b302eededd231b00175b51c202e2d954c45c5b2a988b8b6553116cc0bbb7b748c6c0067d17b898ae34d93915c69b2722b8d364e4571a6c9c8abf5d5f25ba4636003767a640c571a6c9c8ae34d93915c69b2722b8d364e455faeaf92dd231b001b34341802b807a4065700f480cae01e90195c03d2032afd757c96e918d800e5842454973e39c8b28de4f9be51bc9f37ca3793e6f946f27cdf2862d38216e918d800b07a5e10946f27cdf28de4f9be51bc9f37ca3793e6f943169c10b748c6c00583d2f084a34d7cd29469af9a528d35f34a51a6be694a18b4e085ba4636003cc24074a619682ef0c32d05de1865a0bbc3013e71c36e918d800c32d05de1865a0bbc30cb417786027ce386dd231b001f06262a830bb035d2617606ba4c2ec0d749809f38e1b748c6c007c7d303d0b8716b14970e2d6292e1c5ac525af28a436dd231b001ee4759de2e1c5ac525c38b58a4b8716b1496bca290db748c6c0072cd47dd8b837a1451706f428a2e0de85145af28a436dd231b0017b34a5942b6d7412c56dae8258adb5d04b156f5193ab748c6c0056dae8258adb5d04b15b6ba0962b6d7412c55bd464eadd231b00162f84c1b2b60cd45856c19a8b0ad833516156f5193ab748c6c0071faf9090a2fa3582145f46b0428be8d608517d1ac10a11004b35ba46360028be8d608517d1ac10a2fa3582145f46b042844012cd6e918d800a2cec8e69459d91cd28b3b239a516764734a11004b35ba4636003675543604c1f4d5c4983e9ab89307d3571260fa6ae24b52be64edd231b001b3aaa1b0260fa6ae24c1f4d5c4983e9ab89307d357125a95f3276e918d800d9d550d813034b96e2606972dc4c0d2e5b8981a5cb712d4af993b748c6c00e93e305388c3af4dfdba463600649719dce40e8367b2dd231b001855bf9e030ab7f3c05fea298dedd231b00184dab311309b566225fea298dedd231b0018285ae852dfc9889c5bf931138b569cb325ba4636002dee3b5665bdc76accb7b8ed5996ad39664b748c6c008316b9674ad36c75d95a6d8ebb2b4db1d76557fa1a42dd231b001ef3caa4a2b41204a8568240950ad04812a155fe8690b748c6c00716b13124a27b2c94944f65929289ecb252513d964a4a094bb5edba4636002bed03adc513d964a4a27b2c94944f6592928252ed7b6e918d800fb78329d944a029f62894053ec51280a7d8a25014fb1412976bdb748c6c0057278f86897bf91cb12f7f239625efe472c4b1519ba6dd231b0015c9e3e1a25efe472c4bdfc8e5897bf91cb12c5466e9b748c6c008108dfecc979ba8cb92f37519725e6ea32e4bcdd465c962a3374dba463600672b828464681fb80c8d03f70191a07ee032340fdc0645dfd5c5add231b001f05a5d022340fdc064681fb80c8d03f70191a07ee0322efeae2d6e918d800f82d2e81119ce79382339cf27046739e4e08ce73c9c1177f5716b748c6c0071af3a36c82485c3890490b8712092170e241242e1c4815523a15ba46360040619ae0241242e1c482485c3890490b8712092170e240aa91d0add231b001c6bce8db208cb41b44119683688232d06d10465a0da205548e856e918d800ef62cad28edd5376fb748c6c00e6be54b01432d640e9a0faa8f21b2004f376e918d801bba877452bc9e06b74504a814c6f73dd444a75670ba8c42b17b9b748c6c0061177a014c22ef40297eb2138db748c6c0060f752ce8c1eea59d17eb2138db748c6c0089f42fdc4b773593916ee6b2722d3ba07756e918d800b73a396d96e7472db2d3ba07756e918d800df986fec1596f7ce02b2def9c05541fcf9add231b001adb6b3a82b21734fa5642e69f4aa83f9f35ba4636003749e0c3e50fe11d34a1fc23a6943f8474d28065c8276e918d800dd27830f943a2c21e28745843c50e8b0878a0197209dba463600411715f884ba0446ec974088dd92e8111bb256bba87f6e918d801045c57e212e39e9bf25c73d37e4b8e7a6fc95aeea1fdba46360029f7d06084642770a08c84ee1411688c46cb748c6c007d3be344c8c6888b0918d11161231a222c24634445848b4462365ba4636002bf27790040e4a9a5481c9534a90392a6952036769336e918d800afc9de4010392a695207254d2a40e4a9a5480d9da4cdba4636002bf27790040da0e40881b41c811036839022036769336e918d800f1024b508ee1b71031dc36e2063b86dc40c770db8818ecdea4c5b748c6c00788125a84770db8818ee1b71031dc36e2063b86dc40c766f5262dba4636003c4092d423b7fd828c76ffb0518edff60a31dbfec1463b37a9316dd231b002fef1ab2d2aab06f4836290edc06c521db80d8a43b701b14876e03602653cadd231b002fef1ab2d2aab06f4836290edc06c521db80d8a43b701b14876e03602653cadd231b002fef1ab2d2aab06f483625a21146c4b44228d89688451b12d108a3602653cadd231b0014226fd54192a24a7c232ad93083a1e590186a8272c40cda532b617e6910802d6915760594f2ae40b15b2eb01610d8ee2dd231b0019664564d1bccead6825dc2c8143a1e590186a4106650cda532b617e6910802d6915760594f2ae40b15b2eb01610d8ee2dd231b0013e49ba091909fe64622ef5995c39bc9cae86a3832810cd5fab4417e6910802d654f9f05947bf5c0b15b2eb01610d8ee2dd231b0015d52e08c1b043b04623eed211c39b146d38663d8bfc0bd974eb214f3ec82829227a30850d5168f0a04c39e613df29a58276c01875ba46360021eae6b802ac6fa3203e0bc2eb8682f28f60bfe9dbfa178a4dcf029844d1985188e3060a1aa2d1e1409873cc27be534b04ed8030eb748c6c003c3384cf04d7d038b07b35eec60cf2156f217e7d24c82f04b09d853089a2e0a311c60c143545a3c28130e7904f7ca69509db0061d6e918d800c1afeb1517dbb80e4b748c6c0060b7f8d88beddc0725ba4636002dbd1412e5a399c442dd231b0016d770b042d1cce2216e918d800ac38b58215411613db748c6c0056038ca94aa08b09edba46360029fc8583c50be8d5c89f9e28b4dba46360029fc8583c50a9569189f9e28b4dba46360038191f5a64b60bff7c96c17fef92a674196b748c6c0070323eb4c969e40f412d3c81e8254ce832d6e918d800b0cba63d9180bca4d23017949a45648c70add231b00161974c7b22fa7531245f4ea6248ac918e15ba46360036004b90e40a5252e8814a4a5d100bd21efb748c6c006c009721c813568951026ad12a2017a43df6e918d80154200f750ed1d5f271da3abe4e3b4757c9c75f4090ddba463600550803dd43b407e3307680fc660ed01f8cc1d7d024376e918d800b7f490b60d7a629951af4c532a35e98a6546b8981245ba4636002dfa5c8a035e6481b46bcc90368d799206d1ae2604916e918d80093eba32e8d17d06d81351d921a1fc0045b439036e8a0694237910c337b6ba16661609c2c2066d9857d3e669b748c6c00491a167d4675f4b9689983f59e0fe0022da1c5b1379c348b20da8619bdb5d0b3226ab81610336cc2be9f334dba46360013738d9c41f8442d7c347126c08599da7f409b33df6c11c82c05c21b345ee040ace28608159c5080e743033c1c56917f836d91d2306baa85f60d3063dd819cbe776dba463600181012f8022e39b8d03920c854060364a2f0a6538db4123e8705821d5dedf040ace28608159c50c0e94978a81ca36f4a037cc6d9006db23a440d7550bec1a60c7bb03397ceedb748c6c002abc4a03c450efeaa0704512da0bb1a4dba13c1aec80237314e7846e629cf08dcc539e11b98a73c237314e7846e629cf08dcc539e11b98a73c237314e7846e629ceb748c6c002640972c03ddbeefe0659bdeab0ab0e082a125db63a4237314e7846e629cf08dcc539e11b98a73c237314e7846e629cf08dcc539e11b98a73c237314e7846e629ceb748c6c002062905d040c520ba0818a41740acb859ec0565c38fadd231b000818a41741031482e82062905d02b2e167b015970e3e i⟩⟩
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
def select1080 : ℕ → ℕ := Iris71.Certificate.entry 8 0xb1b375757575b19e75757575b19e75757575b1b0ab75757575b18f75757575b18f757575759a9e75757575759aa375757575759aa275757575758d928f75757575758d7675757575758d767575757575b1ae75757575b175757575b1a475757575aaa475757575aaa975757575aa92757575759a8f757575759a75757575759a76757575758d8c75757575758d75757575758d7575757575877b7575757575877b7575757575877b75757575751e85751e8375b1757575b17575758d8f7575758d757575758d93757575758d7f75757575897b7575757575897675757575877f7575757575867675757575867675757575867f757575757584837575757575847f7575757575847f7575757575827b7575757575827f7575757575827b7575757575807f751e7d7c7b751e7a7978777675aa757575aa7575758da77575758d7575758d917575758d7b757575887b75757575887b75757575827f75757575827f757575758276757575827f75757575758176757575758176757575758176757575757e7775757575757e7775757575757e7775757575751e797675757575751e797675757575751e797675757575751e6e655d572d2b2b2220201f1e73675f572c2b2b2220201f1e6d645c562c2a2b2220201f1e52483f39332d27242221201f1e4c423b352f2b26232221201f1e49403a342e2a25232221201faa7575aa75759a75759a75758d75758d75758776757587767575827b757575827b75757582767575758276757575807b757575807b7575751e7c757575751e7c757575751e76757575751e76757575751e4d453f3b332b2b21201f1e4b443e3b322a2b21201f1e191513100e0c0a09090705030201001e1c1614110f0d0b090908060403020100cccbc7c3bfbbb9b9b9b9b9b9b9b9b9b9ccc8c4c0bcbab9b9b9b9b9b9b9b9b9b9d3cecececdd4d3cecececdd4
theorem outside1080 : Outside catalog1080 404 27 184 184 = true := by decide +kernel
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
  exact ⟨j,hj,hv.relax (by positivity) hcls (by rw [h₁,h₂]) h₃ h₅ hz (Or.inr (by rw [h₁,h₂]))⟩
theorem first_vote (v : book880.Valid 956 1485) : FirstVote := by
  unfold FirstVote
  rw [show E₁ = ((16834:ℕ):ℚ)/↑(1000:ℕ) by norm_num [E₁]]
  exact Book.voting v (by decide) verified880 outside880
theorem second_vote (v : book1080.Valid 1486 5369) : SecondVote := by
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
def weight134 (h : ℕ) : ℚ := (36431+h)/((134/1000)*p7000:ℚ)
def NarrowValue : Prop :=
  ∀ {g : Decoders} {w : K} {t Γ : Finset K} {h d e m : ℕ}
    {f : MvPolynomial (Fin 2) Ω},
  Packet g w t h → 956 ≤ h → h ≤ 5369 → Γ ⊆ t →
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
  Lbound : (36431+h:ℚ) ≤ r.L*((129/1000)*p7000) ∨
    ((36431+h:ℚ) ≤ r.L*((134/1000)*p7000) ∧ r.L ≤ r.α ∧
      10000001 ≤ 4000000*(r.μ*r.β-1)*(r.α+r.L))
  ebound : (47323+h:ℚ) ≤ r.e*(3*h)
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
    Packet g s t h → 956 ≤ h → h ≤ 5369 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    Fits r (tray F A B) h →
    (∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z)) →
    r.μ*p7000*planeB F < (Γ.card:ℚ) →
    Q ∈ successive (layers g s t h (planeA F*A) (planeB F*B) n) F i →
    ¬F ∣ Q → (n+1:ℚ) ≤ (3*h:ℚ)*envelope r (tray F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree)
def BadPrice : Prop :=
  ∀ {g : Decoders} {s : K} {t Γ : Finset K} {h d : ℕ}
    {P : Ideal R} {F : R} {G : Root F} {H : Raw} {L : ℚ},
    Packet g s t h → 956 ≤ h → h ≤ 5369 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    TwoLight P → On g s P Γ → (∀ z ∈ Γ, ¬Regular F (jetH H) (botH H) (point g s z)) →
    6*planeY F*planeA F < p7000 → (36431+h:ℚ) ≤ L*((129/1000)*p7000) →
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
    (hu : (36431+h:ℚ) ≤ u*((129/1000)*p7000)) :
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
