import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.CompanionNqStep30473
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0xad70bf7d0096f002712f83d700be7e2f9fda8ebd138086b301d1d7ae37f06f1be7e01fef9ff999a08ae17ddfe7a087df3f02cf
private def _h1:=0xbb85d7e20153871a25e1aefc3ac181ac1e5ac18f583ebac1849c32a57fdc9c31aa61dc4fd9d603be12b86e17021f67ad834f
private def _h2:=0x2ee17052bfe9f10095c2f87f4707f4701fa3e2fd1c3fd1f97f474dc83ee1ffb578e95ff3a70e7ae17dae73ab1d7b069f
private def _h3:=0xbb85c16d5fa7c402512f02e17088970112f088970e25f148972625f15c83e1720fb97fb6afc31939e8979bfa3ab1d7b069f
private def _h4:=0x57148f76985652ce2338e0671ecce3ea338e2946fa946e6ef0ee2fcb53c4671c4ce3ed837f6291d5837c6cebc0cfc1ac834f
private def _h5:=0x2d70bade202d70b8444b808979912f9444b8444bb444b8ec23b8bf912f088970912f3b06f8ae173dc2fcec5d069f
private def _h6:=0xb5c2e370be5e2052e172112e044bd912fa889716d5f730045b57b8ff225e2225c4897bd9d7763fe057d70b84af
private def _h7:=0x57148e2c1bf36985652ce2338e0671ecce3ea338e2946f306b26946ee3fcce3c4671c4ce3c07ffd70c94b3bd9d784ef
private def _h8:=0x4b8a475da6115837ca52ce119c7019c7999c7ca338e14a37296a79d28dc6ef0ee37e338e1338fbb06f86291cf675f98359069f
private def _h9:=0x2ee17044affa7c401625f13f4748aa4fae1a8184aa4fb87f9ac1f1912e3a25e7b19bf7c4be2b9ce095f
private def _ha:=0x56b85f142825e206ac81948168a25e0225f944bc6897f5897851d7ba8ebd70be8359d225f80ff701254f7aac81918dae84ef
private def _hb:=0xbb85cbf1005095c5aefc1d60c06b078b5830f583e5d60c1270cd270c354c3b87fd9d61a57fc6897b370b8a12bb6cf5b069f
private def _hc:=0xb5c2e3b57e5e204912f05c2e4225c089790897344bea225c5b57dcc0116d5ee3fd12fdd9d7763fee44bf5fa384af
private def _hd:=0x50ac2404bd4438dc4723f236a862f
section ProofsZhPayFst73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=(nG 0x836c24)
private abbrev JB:=(nN 0x7f2039)
private abbrev JC:=(nI 0xc1ec10856)
private abbrev JD:=(jI 525706 0x43e171786a743fcc007090d3d)
private abbrev JE:=(nAs 0xc04303984e21d2406)
private abbrev JF:=(nI 0xc10c1e856)
private abbrev JG:=(nG 0x83688e)
private abbrev JH:=(nI 0xc10856c1e)
private abbrev JI:=(nI 0x856c1ec10)
private abbrev JJ:=(nCQ 0x1e0071ff12a7)
private abbrev JK:=(nI 0xc1e856c10)
private abbrev JL:=(nN 0x7f2039)
private abbrev JM:=(nG 0x840852)
private abbrev JN:=(nW 0x41c773f0a5)
private abbrev JO:=(nG 0x83e852)
private abbrev JP:=(nKX 0x8841d7f81a0820f)
private abbrev JQ:=(nG 0x82ec30)
private abbrev JR:=(nW 0x41c773f0a5)
private abbrev JS:=(nBl 0x2e0399d038187)
private abbrev JT:=(jI 2282514 0x58b85e3a633c4c3aad12f1c4bc1781b9225c112f1225c6225faafcb6700cdac4bc28ebdbb9fa501cef03703beb69582cf)
private abbrev JU:=(nDN 0x35ae17e370bfc2a59344bf1c4bf02e17e4897c112fc4897c6897faac03a28ebd88a542c4bf2a3af6646c0ea7d70bf053e8dae82cf)
private abbrev JV:=(nGA 0x14b4523f1958923671f0369d02338f019c7c6ce3f17a1481d0b01587e49f42c033a4c38df99c7b2f782428a47ce7434c8ad78f6984059f)
private abbrev JW:=(WD 59 (nAB _h0) (nAB _h1))
private abbrev JX:=(WD 52 (WD 60 (nQz 0x16e172f880444bc1fa3b338f23907ce1f912e752cfba25e0b85c6fd1fc8ebd81af) (nF1 _h2)) (WD 48 (WD 53 JS (nBV _h3)) (WD 61 (nIC 0x203014340389ea8588027f) (nF1 (_x0 (_x0 (_xR _h3 22 337 0x4ed) 277 0x49f) 1 0x5a6f3619a43f11829e31efbb0a1526f1fad575)))))
private abbrev JY:=(WD 50 (WD 58 (nAp _h4) (WD 52 (jI 1967378 _h5) (WD 48 (nD5 _h6) (nAz _h7)))) (WD 44 (nHZ _h8) (WD 52 (nBU 0xbb85d7e202ff470912e044bcd12f948974c4be9720fb8df225c28979d28de6897ad12f0dc2e76d5f819f8ebd834f) (WD 48 (WD 53 (nBl 0x2e0399d038187) (nAp (_x2 _h7 293 0x2b8a45a6ab88d41dc874dfa3203 6 0x1c1c14fae11c1c01e02a4802a48450701c4785ecc35d05ca3001))) (nBV 0x8b8a4786d4f26d30a5ce3c5a59c1671c0ce3c6671f959c70528ded4a37b91fb38e0e71e7bbc3d2b9ef2e71e0d9d7f306b3069f)))))
private abbrev JZ:=(WD 60 (WD 62 (WD 48 (nJ3 _h9) (WD 63 (nAb _ha) (jI 2098318 0x96291c0b53d2d309573de0c1bd8c1bce17b38f90ce3999c7be26fa2e7b9d9d7e753c81af))) (WD 51 (nKd 0xa0184f5771bf07165c3f9a8c095f) (WD 53 (nK 0x186a43341f1059431) (jI 2155790 0xbb85c1b85c9f10054e1c44e1da3b5c9720fb87f912e3a25e2a967f29c3835dfb31d7b069f)))) (WD 58 (nBV _hb) (WD 44 (nHZ (_x0 _h8 117 0x8fdb067ed8229f8119de04cef043db06a032248f)) (WD 52 (nF1 0xbb85c1b85c9f1007b85c144bc1fd1c1225c044bc2225c3897c5225d3720fb8bfa83bd6946f7fe8e4b6aff31d7b069f) (WD 48 (nB3 _hc) (nAp 0x57148e328df369852671e252ce2338e0671e4338e6ce3ea338e2946f306b26946ee3fd9c7c09ffd70b99c7cd9d79851384af))))))
private abbrev Ja:=(nW 0x41c773f0a5)
private abbrev Jb:=(nBV (_xL _h2 16 0 0xc1893b3bfb00cdb2bf4fe7fa6497eaf7fcf917c6f193f030b0d7bd8d5a178fa8c749491acac8dab1059f))
private abbrev Jc:=(nEB 0x5970b87263d27880a9b771044b8044bc4112e3225f2844ba5fa3cae41e1720f723f112f3a51bf66ddeb1d7a76d5f059f)
private abbrev Jd:=(WD 48 (WD 53 (nBl 0x2e0399d038187) (nF1 (_xR _h2 8 0 0xcd553b3bfb0c71b23dffe6b6de1d8dc1e8826f9509c104208383a3c234a0f399d3ddd8b6667d99))) (WD 61 (jI 398858 0x28240e02a0e82389fd6f1d2c) (nF1 0x2ee1705fd5e9f100544bc344bc0513f888970112f088970e25f148972745738ffa51bf2e41faa89feb1d7b3c64e059f)))
private abbrev Je:=(nW 0x41c773f0a5)
private abbrev Jf:=(nG 0xc3182e)
private abbrev Jg:=(nHZ (_x2 _h8 96 0x3d2c0c35d0030a0095241952406fdb0453f0233bc099de087b60d4064495e2a487 6 0x38000001))
private abbrev Jh:=(WD 59 (nAB _h0) (nAB (_x0 _h1 5 0x1f00000001)))
private abbrev Ji:=(nDN 0x25a291f6b4c2afef3e6ce3c13df7919c70338f119c71e71f299c70ca372b83fef28dc7de1ce9ff907f14523c0ffa0d672b3af82cf)
private abbrev Jj:=(WD 52 (WD 60 (jI 2102670 0xa5c2f0257fc8788122e17c07e8f8b907ce1fc225e34aff8d4b3e75c2f98739e98ebd81fa3fa) (nF1 (_x0 _h2 6 0x30000001))) (WD 48 (WD 53 (nBl 0x2e0399d038187) (nBV (_x0 _h3 6 0x30000001))) (WD 61 (jI 398730 0x101141a00e27d482c89a) (jI 2286866 0x2ee170495ff4f8804a3ee015de1112e0225e1112e1c4be2912e5a3af6e37e4a37a40c73e019b3a3ee6b9ceac64e069f))))
private abbrev Jk:=(WD 50 (WD 58 (nAp (_x2 _h4 187 0x22e208000003 5 0x380000001)) (WD 52 (jI 1967378 (_x2 _h5 157 0x1a1204000003 6 0x1c000001)) (WD 48 (nD5 _h6) (nAz _h7)))) (WD 44 (nHZ (_x2 _h8 143 0x45c408000001 6 0x38000001)) (WD 52 (nBV (_x0 _hb 16 0xef44048ca0192b06e27bd97dff878c601e32f18e899f24a2c2afe8e7b8840721cb4b989274650fc060be5)) (WD 48 (WD 53 (nBl 0x2e0399d038187) (nAB 0x56b85f195ffcbc40d625f22e17c912f044be644bfaa25e1475eea3af4ce0238df44bc312f95300631b5d02ff12f979cf04af)) (nAB 0x97148f1b53d369855ce3cb4b3859c70671e6671fab38e14a37cc1accd28dee47d9c70e71e01fff5c395cf7ae71e1b3af84ef)))))
private abbrev Jl:=(WD 60 (WD 22 (WD 62 (WD 48 (nJ3 _h9) (WD 63 (nAb _ha) (jI 2286734 0x8a8a4785a9e45a6154b9ef8c1bc8ea798e0de385e671f9338e3ce3cfaf59a173de6b3af827f))) (WD 51 (nKd 0x280613d471bf07165c3fb955069f) (WD 53 (nK 0x186a83e219a86282c) (jI 2151951 0xb2e17825c2f24f1022ce1c24e1d03907c1720fb89fd12e1e25e154b3ecce1c0f39cbc75ec176bb4)))) (WD 48 (WD 52 (jI 2155918 0x2dc2e2f88015c2ea3907ce1fc8970d12f0d4b3e8b85c2b85c04affae3af604fac37e8d6) (WD 53 (nBl 0x2e0399d038187) (jI 2098447 0x2b5c2f0caffa5e204a897e47e8f923af351d7861c04e1fe225e7225f2b730867b7ae897e539cf095f))) (WD 64 (jI 2098575 0x8b148e0170b25a6109cced6a59e460f90a9679c1f8ce39cce3cf7d724733b1399d8327ce018376) (jI 2151698 0x2cb85e14affa4f102ae7385fb700fdbe2fdb86fdbf2fedc188392953b1c41ce0ff71f3e25e7c4caebce777a1e059f)))) (WD 58 (nBV (_x0 _hb 6 0x10000001)) (WD 44 (nHZ (_x2 _h8 117 0x8fdb067ed8229f8119de04cef043db06a032248f 6 0x38000001)) (WD 52 (nHc 0x2ee172fc402512f07f47048970112f088970e25f148974dc83ee2ff12f96946f7a25e0dc2e3b6afef1d7b06df) (WD 48 (nB3 _hc) (nAB (_x0 (_xR _h1 13 327 0x157e3b2fc75) 0 0x25c8f573741cf3d6985f470421f89adf9c04a743803)))))))
private abbrev Jm:=(nW 0x41c773f0a5)
private abbrev Jn:=(nHZ (_x2 _h8 96 0x3d2c0c35d0030a0095241952406fdb0453f0233bc099de087b60d4064495e2a487 6 0x58000005))
private abbrev Jo:=(WD 59 (jI 263692 0x63222081258e77f030fc961896c) (nAB 0x2ee175f880544bc689786e170ed5e06d5f96d5e3dabfaed5e1225ca95ff760df8ac23dc5fdc2e03ff70b80bfb62edc257036f))
private abbrev Jp:=(nHj 0x22d148f5ad30a5fde7c6ce3c09efbc4671c0671e119c70f38f8a671c1946e2b83fe7946e1f7873a7ff20fe14523ee8359c5675f059f)
private abbrev Jq:=(nF1 (_x0 _h2 6 0x2024668019137e9062e9d401))
private abbrev Jr:=(nHc 0x2ee172fc402ee170512f0225f0912f0d12fe544bc344bcf60dfb87f912e3a25ecdc2e3a57fdf1d7b3e0de06df)
private abbrev Js:=(jI 2156050 0x2ee170370b89f1002a25e0d12f0689780897c1225e0d12fe2a25e3dc83e0b907dc4fe44ba58ebd86e738ffd1c3c073f6)
private abbrev Jt:=(jI 2151698 0xb2e17852bfe93c40ab9ce1225c0897848970c897e544b9ee41f0b907dc8fe25eec75ecfce72d70be7a6678625e069f)
private abbrev Ju:=(WD 42 (nBj 0xbb85c24affcf8805897c689782e171112e044bc444b8e25f2912eb475ede019b757eb7979a25e5739d66d5f83ef) (WD 32 JM (WD 32 (nKX 0x8841d7f81a0820f) (nDN 0x4b4523c5c1ff95a6156359f3671e09efbc8ce3819c788ce38f38f94ce38651ba506b33946e37d70dd7fb9cfeb5add2b3af840f))))
private abbrev Jv:=(nW 0x41c773f0a5)
private abbrev Jw:=(nGv 0x8effe439a)
private abbrev Jx:=(nCs 0x129a019c0874ba411882880ff)
private abbrev Jy:=(nBj 0x26e170dc2e83f47db75e2225fe444b8c8974a25fe287279b9ce3475edcdfa25e344bfd6019b033e9aaf8b231e6897f842f)
private abbrev Jz:=(nN7 _hd)
private abbrev J0:=(nKd 0x90a60949421543a11c4fe47760b1f)
private abbrev J1:=(nKd 0x90a60949421dc2387fc969aa60b1f)
private abbrev J2:=(jI 533516 0x3406498097814ab1d8a6fbe97c097f058f)
private abbrev J3:=(nNd 0x187ee798495cde2dcb349dcf07dcf3392cf9c6e98002e98191dcf1a6e590fd31c6b0c7b3372c9c2fdea0c6837b51828400afd02ffc10ff73cc2df6f03ef)
private abbrev J4:=(jI 2016786 0x95c2f0657fc8559f121bc0a1ce8317e062fc01477a4ab3e0a9df8e63060a9dfb79fe1bcac4b8339cf36e3d1c37be)
private abbrev J5:=(jI 1416 0x18073bec99116)
private abbrev J6:=(nEW 0x2008442069b9ff8929a340)
private abbrev J7:=(nF0 0x498a470c523a1a2bcc3938719c77c13b8625fc2ad6e579c50c4bfb71f8ce384ce3c16fd193f2671e1552708df)
private abbrev J8:=(nFz 0x53148e3148f0d15ec3938e338e6338f704ee312fe2ad6eaf38a312fee7fcce3c5193c0cf99c78aa93846f)
private abbrev J9:=(jI 2552848 0x1524523e24523eb488045641319c7c39c7c6ce3c6ce3c04fdac39dd2fc6a2eae71f1cca8198c949d5d6497baf846f)
private abbrev JAA:=(nH6 0x10109428819ce7748aa500ae810f)
private abbrev JAB:=(WD 41 (nOY 0x220184640a2b4040323a3fa0a97a1e8085f) (WD 26 (WD 43 (WD 45 (nH8 0x22941783aff6a050934ea5040f) (jI 2831376 0xea6b36786b36794eb2106174803e1b2a101cf8501cf8c80e78c80e7ad18a6b75ff00f239a039f091e210849550c5259056f)) (nBj 0x525c2f8970bea02508b2e74e4e4712f8625f1f27203939f8b2e701fee2a8b9ff55253a510e8093f2729e4e571d7b834f)) (nGv 0x8effe439a)))
private abbrev JAC:=(nHp 0x126291c3148e51ac115d681157586671e1338f1aaeb02aeb5d75a076b0e6dafcf0380e7e7c9f8deeb9cd289aabac955d6040f)
private abbrev JAD:=(nF5 0x2339ed78e7b5ea1e7108b252176f2c26abe29aaf99355e64d57df112a314960b1d12f14963a7f4d57c4abad027e105a846f)
private abbrev JAE:=(WD 45 (jI 2286609 0x26e170dc2e8e73c844bfc912fe0897ff739e7475edb5ff84e073f00cdb9ac019f5da44bf8a25e1fd1ca44bf840f) (jI 2552849 0x424cf6bc4cf6bd7c2789223bd26aba66ab804d57f9223bde8256dd2feadadbbc0e0b9cf6cd57089aaf8a3987acd57040f))
private abbrev JAF:=(nG 0x85882c)
private abbrev JAG:=(WD 45 (nBV 0x9b85c1b85c501dc2e82c442a38d12f0512f0c89702151e4e82cf9aac96fb7b9fffe8e1ba0bc26561e85474a151e71d7b059f) (jI 2556944 0x21267b5e267b5eb12fe249a1f89aaf0cd578d355c69aaeb534cf50ed749530fb9bf9aaf1a3987aaaeb016fd04ad82cf))
private abbrev JAH:=(WD 45 (nAB 0x1370b86e17280ee2e82c88547344bc28978c897042a3d3a0b019f6fb7b9fffd1c6e82f132b03355b50a8f28547b8ebd834f) (jI 2557456 0x81267b5e099ed78b12fe092687c89aaf03355e0d355c1a6ab8b534cf3ca987dcdff355e0d1cc3c555d6021dae8e8256f4))
private abbrev JAI:=(nBH 0x69b85f8dc2fdd02d04ff053ce20a3b4144bf8a25fce25f03ce2d1a825bf47c76bc3bf47cfc613a3fd414047fce24f9c4b855d834f)
private abbrev JAJ:=(WD 47 (jI 525329 0x700cc869229282a22206a3a22e7fe54c09fa3a042f) (jI 2425748 0x2170ba97e02970b8044b826f0b148b4937840e93214a121cd842be86c704ef14a1239fd48b5a2e17009f37840225e09c71ccde1010f))
private abbrev JAK:=(nG 0x82c858)
private abbrev JAL:=(nG 0x8a88a4)
private abbrev JAM:=(nAL 0xc020041a36fff3442e40)
private abbrev JAN:=(nDT 0x64b8040305c08daffcd636c6)
private abbrev JAO:=(nEW 0x2008442069b9ffa909a340)
private abbrev JAP:=(nA0 0x153148f8c523ea11489a5bd4ce3c6671f899c7e79c780ce3fe696f45ac3996b0e5b5ff81c053f9c7adf364f2f8023f8449738f040f)
private abbrev JAQ:=(WD 45 (nEr 0x9b85c6e17852ce112f144bcc89701feea58bf46a8169bf46dafea935225c512f05bf1a8ba5b026d5858f) (nF5 0xe9acd9c6b36750d5d84347e09d976101cf14073cc80e701ff7ba28bb5362a35498416a6ed4db71f2039c501cf06be478805af))
private abbrev JAR:=(jI 1836304 0x5a8ee8ab3cccaf0512f0a25e051de5567869df2971e1914434efb7bf912f751dee437a6e1709df)
private abbrev JAS:=(nN7 _hd)
private abbrev JAT:=(jI 394379 0x318805835074be737840601ff)
private abbrev JAU:=(jI 1160 0x180e77e5ba01ff)
set_option maxRecDepth 22000
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZhPayFst73

section ProofsHPayYes73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
set_option maxRecDepth 22000
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsHPayYes73
