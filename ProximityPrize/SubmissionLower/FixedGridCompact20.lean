import ProximityPrize.SubmissionLower.FixedGridMeter20
import ProximityPrize.SubmissionLower.FixedTreeStream20
import ProximityPrize.SubmissionLower.FixedShiftCode19
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace aaa.aeP.FixedGridCompact20
open FixedTreeStream20
private def field0 (n : Nat) : Nat × Nat :=
  let w := Nat.shiftRight n 2
  match bits n 2 with
  | 0 => take 0 97 w
  | 1 => take 0 100 w
  | 2 => take 0 128 w
  | _ => take 0 133 w
private def field1 (n : Nat) : Nat × Nat :=
  let w := Nat.shiftRight n 4
  match bits n 4 with
  | 0 => take 0 50 w
  | 1 => take 0 78 w
  | 2 => take 0 124 w
  | 3 => take 0 167 w
  | 4 => take 0 217 w
  | 5 => take 0 285 w
  | 6 => take 0 374 w
  | 7 => take 0 461 w
  | 8 => take 0 566 w
  | 9 => take 0 713 w
  | 10 => take 0 912 w
  | 11 => take 0 1247 w
  | 12 => take 0 1839 w
  | 13 => take 0 2464 w
  | 14 => take 0 3220 w
  | _ => take 0 4705 w
private def field2 (n : Nat) : Nat × Nat :=
  let w := Nat.shiftRight n 4
  match bits n 4 with
  | 0 => take 0 0 w
  | 1 => take 0 153 w
  | 2 => take 0 193 w
  | 3 => take 0 242 w
  | 4 => take 0 307 w
  | 5 => take 0 355 w
  | 6 => take 0 398 w
  | 7 => take 0 461 w
  | 8 => take 0 524 w
  | 9 => take 0 576 w
  | 10 => take 0 616 w
  | 11 => take 0 680 w
  | 12 => take 0 767 w
  | 13 => take 0 859 w
  | 14 => take 0 981 w
  | _ => take 0 1274 w
private def field3 (n : Nat) : Nat × Nat :=
  let w := Nat.shiftRight n 4
  match bits n 4 with
  | 0 => take 0 0 w
  | 1 => take 0 18 w
  | 2 => take 0 38 w
  | 3 => take 0 78 w
  | 4 => take 0 98 w
  | 5 => take 0 118 w
  | 6 => take 0 138 w
  | 7 => take 0 158 w
  | 8 => take 0 198 w
  | 9 => take 0 238 w
  | 10 => take 0 284 w
  | 11 => take 0 338 w
  | 12 => take 0 406 w
  | 13 => take 0 506 w
  | 14 => take 0 690 w
  | _ => take 0 1038 w
private def values0 : Nat := 0x1c7b8ef1ce37c6b8cf18e2fc5b8af14e27c4b88f10e1fc3b86f0ce17c2b84f08e0fc1b82f04e07c0b80f00dffbfb7eefcdf7beb7cef8defbdb7aef4de7bcb78ef0ddfbbb76eecdd7bab74ee8dcfb9b72ee4dc7b8b70ee0dbfb7b6eedcdb7b6b6ced8dafb5b6aed4da7b4b68ed0d9fb3b66eccd97b2b64ec8d8fb1b62ec4d87b0b60ec0d7fafb5eebcd77aeb5ceb8d6fadb5aeb4d67acb58eb0d5fabb56eacd57aab54ea8d4fa9b52ea4d47a8b50ea0d3fa7b4ee9cd37a6b4ce98d2fa5b4ae94d27a4b48e90d1fa3b46e8cd17a2b44e88d0fa1b42e84d07a0b40e80cff9fb3ee7ccf79eb3ce78cef9db3ae74ce79cb38e70cdf9bb36e6ccd79ab34e68ccf99b32e64cc798b30e60cbf97b2ee5ccb796b2ce58caf95b2ae54ca794b28e50c9f93b26e4cc9792b24e48c8f91b22e44c8790b20e40c7f8fb1ee3cc778eb1ce38c6f8db1ae34c678cb18e30c5f8bb16e2cc578ab14e28c4f89b12e24c4788b10e20c3f87b0ee1cc3786b0ce18c2f85b0ae14c2784b08e10c1f83b06e0cc1782b04e08c0f81b02e04c0780b00e00bff7fafedfcbf77eafcdf8bef7dafadf4be77caf8df0bdf7baf6decbd77aaf4de8bcf79af2de4bc778af0de0bbf77aeeddcbb776aecdd8baf75aeadd4ba774ae8dd0b9f73ae6dccb9772ae4dc8b8f71ae2dc4b8770ae0dc0b7f6fadedbcb776eadcdb8b6f6dadadb4b676cad8db0b5f6bad6dacb576aad4da8b4f69ad2da4b4768ad0da0b3f67aced9cb3766accd981f63e87c8f81ee3d87a8f41e63c8788f01de3b8768ec1d63a8748e81ce398728e41c6388708e01be3786e8dc1b63686c8d81ae3586a8d41a6348688d019e338668cc196328648c818e318628c4186308608c017e2f85e8bc1762e85c8b816f65ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581b015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541a814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501a013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd16c2d45a0b31642c4580af15c2b4560ab1542a4540a714c294520a31442845009f13c2744e09b1342644c0979b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c19812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e414819011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e3309612a250498921222404788e11a2304588a1122204388610a210418828cb19231c628c31822fc5e8bb1722dc5a8b31622bc568ab15229c528a314227c4e89b13225c4a89312223c4688b11221c428831021fc3e87b0f21dc3a8730e21bc3686b0d219c328630c217c2e85b0b215c2a8530a213c2684b09211c228430820fc1e83b070408800fe1f83e87c0f706e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1c3d0790f01dc3b0750e81cc390710e0f19e2bc4786f09e0bc077eef9debbc776ee9dcbb876eed9dabb4766ec9d8bb075eeb9d6bac756ea9d4ba874ee99d2ba4746e89d0ba073ee79ceb9c736e69ccb9872ee59cab94726e49c8b9071ee39c686f0dc1b43606b0d41a434067718e2dc5389710e1dc3385708e0dc1381700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8c330650c818c313626c2d81afb5e6bad71adb5a6b2d61abb566aad51a9b526a2d41a7b4e69ad31a5b4a692d21a3b4668ad11a1b42682d019fb3e67acf19db3a6721843005f0bc1742e33866ecd99ab34666cc998b3065ecb996b2c656ca994b2864ec9992b24646c8990b2063ec798eb1c636c698cb1862ec582d85a0b21602b8560aa1518ab14626c4988b1061ec3986b0c616c2984b0860ec1982b04606c0980b005febf97eafc5f6be97c8530a4be17baf65eabd179af25e2bc177aee5dabb175aea5d2ba173ae65cab9171ae25c2b816fade5ba1456e2db5b4b656c2d75acb556a2d35a4b45682cf59c14166acc596b2964ac858eb1962ac4586b0960ac057eaf95eabc576ae95cab856e13c2704d09812c252b656aad159ab2562ac157aae55aab155aaa552aa153aa654aa9151aa25421255029f53ca754e29b534a654c29752ca5424047528a4d49291520a3d4728d51811822a8b514a254428750ca1542283504a054027f08810c210410800fc1f27e4fa9f13da7a4f29e13ba764ea9d13983d0789c938a704de9b936a6c4d69a93483b0740e41c2684ce99932a644c698930a604be9781b8364ba9712da5a4b29612ba564aa95129a5206a9452824f49c9352624b4949252424748c915222434849052023f47c8f51e23b4748e51c0340660c91ba3646a8d119a324628c117a2e0628b51622b4548a51422744c895122234440c017a2144087d0f21d05c8710da1a4328610ba1642a8510982d0588481582a0520a108a1041e83906a0c41682904a0840e81813a0540880d0102604a805001ff3fc7f4fe1fb0487e8fc9f83ee7d8fa9f40467ccf91f1044084f81ef3dc080f69ec3d67a8f49e83ce07c0f1e63ca790f181d038788f09e03be06cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce701a39a730e59ca392064e41c738c714e21c3384704e01bf37c6f40c1bc3766e80b8163726e0db9b636a6d0d99b23626c0d781535c6b4d61ab3546a4d41a734c694d21a3344684d019f33c674ce19b334664cc19702865809995024044ca193324644c801001e63c0718e31a630c598a312620c398630a610c1982302600bf80d2fc5f4be17b2f45e4bc1772ec5d4ba1732e45c4b816f2dc030b696c2d65a8b496801659cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053c0514e29a530a594a292520a394628a510a19422825009f93e0124f49e13b2744e49c13726c4d4041342664c89893025e4b80392d2584ac9512925049c9312524848c9112124047c0311e23a4708d8052344648c1170084588a9142264480191122043c8710d21842c0110a2124208390600241482103000408809001fe3f87e8fc
private def rank0 (x : Nat) : Nat × Nat :=
  let adu := Nat.shiftRight x 2
  match bits x 2 with
  | 0 => take 0 4 adu
  | 1 => take 0 7 adu
  | 2 => take 0 9 adu
  | _ => take 0 11 adu
private def index0 (x : Nat) : Nat × Nat :=
  match rank0 x with
  | (i, adu) =>
    force (bits (Nat.shiftRight values0 (Nat.mul 11 i)) 11) fun j =>
    (j, adu)
private def values1 : Nat := 0x79fe85cce98cda9952ee5d4b59512724bc808db15226c1a7c0f09df3b5766ea1c9b7d6c0d7daf3596b0d5da3b44680cf99e33b66ecd59a333660c9992b24640c718b31061ec3184b0860ac017aaf25deba96fade5b2b5d6b2d55a8b4567ace590af5572ac54ea854d29752ca454828f51aa31422835049fd3f27d4f89ed36a664b695d2925149c92d252484808e914217422821032014007f0fc1f23ce794f19e23a4744e69bf3766e4dc1aa33665ccb190314624c418730a60cbf97b2f2568a29442684cc8e11821a41c828f11de3b8758e81cc3786a8c51842a03a06e07dc7b6fecad7f9424f48d8fd16620c24818fc5efbd5762e41b435d6b6d45a6b4266cc9d8f30e608bf574ae05a6b255fab7568ac154a925009c134a644b08f519a2f43483cf99cb364680cf98c316618c11812f05dcba9622c2548a894c28e4f89211e1fc3f0750e91b42f05c8ac0b60bc11799f2bc8b795c3b7342e65cc595d24618c22808ff1fb3cb78ae5dc5b756ced59a9b4968cd15a0b015febf17d2f45b0b115da955109552a2504989251e23946c88503a023e27c0f49e63b2750d997a2e8574841012003585b8ab14227045836ef5d3367e38c556f6c4d2fa3b2ae54ca694126e4447f8e919a28bc373ae55c4387708de9b6b07604b99682c7586ad549a4d45289d10215426831022033ee700d89a934c68ccd1712b04bc9690a1c2364650a70c609b9f709d895a2774949211f239c728d91a232c4a86b0a600bc473ee79cdb69696cc58bb06598aa95328e4e674ce29ba3485b8b596926e4d8961232083e06d8720da15c07fc1f6fdbbab6cea4b3de6ecd69873065fc8c90d17609c007fefc1ec3c874ae61bdb636a8cf595329634bcd782c6556a51432764d08fd052093fc784e21ad34e638b78a01181e41281af2fe1fa4f39dcf95310618bf76d6915129d73a257ca293f27642c828f111e1e43a8690ca0a4087f6df9be3786aab9d5228b4e49c535247476870fd1f43de75ccf18d2d459ca813d2784c4938fb1f22f44d08910a01bc1726e41adb3757ba1918a2743d85b00de7bba76eea5c0b74674ce1962d2596acd2ea5a4888f90ea053da780ed9d5358664c89592aa538a693b21635c5508a110137dcf3cdebabf39e51c8d8e71449a93323e44c6389f11219c2b81efb9f5be478ee69c2b64698cbd96aa350a971159ec37c55ca193a2443379ae7dc196deb75189e93aa4546f7eafc9ed3916d8cad90afb5b49b1111c832463c959201761e832802efbd5fa2723df1b5341e2daf93863bc0980f015f0bc1724e018fb115dcac9542614c088d0a16620c3305989e12824447881ed1d6b996b7d3ba0b3ce16bd757eaa552a8142a714d29551da35c52850fb5f2bbb742db9a73225c6b88ee95e28c4a4710c80e615bdf781ea1cf79a72ee57c6770ee0d339cb0a5eaaf55dabad56a5d29e2b41b7f2dd9ae3435f2bb56029b49e5b49c0d11a01a027046e91cef8ff04c7b80ee2db3adb50a8f4f09810c1eebcd71edddb2b0353a989169e43b06dca11351ec3cc738e31be06fe27b2f35e23b1f1ae11ba75f653c337f6fa5ceb1f5f69c51991d20e3dc5e84d055e83b0718d297c2f14ca904e81c938664c7a8d204805bde7baf4de2786efcd9bb1f5566cccb97f1e623a6549284ce49ab34e68ca58ab0fa1cc117d8f01bcb6667ebb15d1dc394688b291a132047b86ebda1b0f5ce7cc9f762e9d64ab72da2c4386feb9562ab15409e93ca24420738e394f2962884b8950d2043def6ae5fcb793f1dd81aeb0e5d4b4d616b14f59612563ec708dd101d93ae738e59941cf3683b064892f87e8fa3f01df7a974c677c3b802f85ddb9f726d2da1aff4c296527a41372664848eb18226421804f71ebbc971ce0d7b29f46e7a0e31982d02f82383b069dbf816fadabb0b55e9bc7783aecdbaadf5aaaed5ca35286103ce758e19a93133085047d0b112621bb6f67ebbcab92f16df3bcf42680cbb746e35b4b31602875009cf3522dbf47d4ef1c6b6a69ec758c2b8544a64ef1c13425b098116101f03d8eefddbba347e6ac137f2ef5d7b093e2674ac9031ea13c1880cf79dc38a704cc9852e85129b8fa87ee6db2f6362cc3d7feeb5cdb7d6eedc5aaae95b28dcd0794e25b92ad50e95912a193f6708ce1121822bc57084106127dffacf1fb333363fb5b65ea850499b02df7bd4740e516111f1a8313d9f6be01ae34fe62c978c6f15e0b1742278cb49631e62bbe97ccea9b5b5a5ee4fc951250a80afddfb5f4bdc7a5f17cf799f05604bf1642c45018d30fde33bf744d41409af23a29be17b4eb19a72d64db7f676c6d0d9c73624c42c84b049d33195c28c8ad882085ebfd77adf499ff21632c4b792e45c7b4562abbce99cb1aa33c4b85f0a9fe9ea3b4654bb1321680e7d17a1efdc635167ac4d7dae95caa0b33e6145f8a6ed9d7b15628bacb811b0ba1000a005f61ea3bdf62e43c2b83e71c0f81aff592a990edccb1b53898cd290c12013fc2f69e75cc36ce90c7d40e6cc107e6b914f245378590930f20c9de7aa728dbdacf49e41c6d7b6edd99aab5229ed179f5141fba674b243c810f71da1fc3b062f53dff8e658c6179ad4d9c9db24e43c0d7f4dbd6dab63502a45278ee49b5f4a61fbeb7b2a1d10a1f41a5bcb37fc8990d9f63564245a867ebfd3ba0ef6dd9b8ede582ae34ee4b3a461aaf91615c250467c8714dbbb175a69ad2ba374666fc5f6dab0d2d95a8c1091542924404d82af37e332559ab1961aaf557a7347e5e461839039fc3cc772b7129a3143c758ab03c013c575ae6bc877a2eada3b3f5967644285d05d7f24221c0a7b0f45e0bbff756e4db1a22efd72ad353ea25267b6e8c888b20fa19bb0738da7ab7225f9b2d37e64c1e6c4d21059eef23d4fa373fe6fc3b85ef4d77a9b43e70ca591ee0d915825c86c7abef1d97a6f2ccb97bef2de3b8970acdd2998f22de921842c77ce60e40de18025f06d5382ef75aea9d4d6730c013e1b022602be77a6cad93ac6ce56e95f1a7e63a1ea3c9372ec1d119ecef5da013defa3b36e2ec4976a9d52a97d11566abc2e658fc5774d038d6ee58ea8d3f677be31fa3d3db75cd59886d2547a834ae523d37a2ead890c60bfaf342e15c11806a8d3604207fdc7aaf29d7b3ad9e4546f4a476ce9fc6f58ea8d3d836b3d53616abd071ae25c44c5283df39d9badc6486c3704b7a7f41e37716b0d1386f0bd07887df3bbf0cd43a7345e29be35ce7f41f5306d8be0f0031e0f6b664b596526345a8149dd1714a0f1e037f65eb4eb28ce92104f7026bc377ce2636de56c7589df42342c00df50697caf582a69030b20074564c9e505991939061816c3c5c7ac7acca06a5721400af64ea3d0357692a466003bf92be5786d44b26c2cb93c053a3945846f86d498af08d4518fe4f885214de39748d0274fc3f4b4de83a2fc3ae33bcf3ce4914005dc0f59645c1e83794e5bc9d902e6570e25b972cdd0b639fafbd5a97a7e46185cea5d28d8610a669781c77222e23bbae124d616a7e44875a3fe24a743fb28d52820039bc330d6b0a3b469f8ddd4fd65b9915091dce94446cd12e5f109dc6988aac0bae23bf68ac1946bb7331dfa9905f86779e6e2dc0be84addd95724581afd59819daba6e54c296d2cc00b760a43d0d36cda85ec355271bd138460b038559b649185c4e010f68067e13197bc53af96ce80d773004a693ec2667608752c38807a7de2c51edaaf207789c711c01ac8a79d15a1f2d7cff7b22c02a8b6d7bd540be780b07fe9e5b0515e12bc4b8a9402805823e63b228a0414700300ccf90620e92f8610500c83dec9007dd81f80d0100780921f98811407000
private def rank1 (x : Nat) : Nat × Nat :=
  let adu := Nat.shiftRight x 1
  match bits x 1 with
  | 0 => take 0 8 adu
  | _ => take 0 11 adu
private def index1 (x : Nat) : Nat × Nat :=
  match rank1 x with
  | (i, adu) =>
    force (bits (Nat.shiftRight values1 (Nat.mul 11 i)) 11) fun j =>
    (j, adu)
private def values2 : Nat := 0xb7b6b5b4b3b2b1b0afaead849f9e9d9c9b9a999291908f8e8a877f7c7a7977757270716b65566463475c54494a48454243323e1e232614100106
private def rank2 (x : Nat) : Nat × Nat :=
  let adu := Nat.shiftRight x 2
  match bits x 2 with
  | 0 => take 0 0 adu
  | 1 => take 0 2 adu
  | 2 => take 0 4 adu
  | _ => take 0 6 adu
private def index2 (x : Nat) : Nat × Nat :=
  match rank2 x with
  | (i, adu) =>
    force (bits (Nat.shiftRight values2 (Nat.mul 8 i)) 8) fun j =>
    (j, adu)
private def rushTag (x : Nat) : Nat × Nat :=
  bif Nat.testBit x 0 then
    bif Nat.testBit x 1 then (bits (Nat.shiftRight x 2) 1, Nat.shiftRight x 3)
    else (2, Nat.shiftRight x 2)
  else (3, Nat.shiftRight x 1)
private def rush (wide : Bool) (next : Nat → Nat × Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, n, _, acc => (acc, n)
  | _ + 1, 0, n, _, acc => (acc, n)
  | k + 1, pending + 1, n, pos, acc =>
    force n fun n =>
    match rushTag n with
    | (tag, w) =>
      force (Nat.add acc (Nat.shiftLeft tag pos)) fun out =>
      let pos := Nat.add pos 2
      bif tag == 3 then
        match next w with
        | (index, w) =>
          let digits := bif wide && Nat.ble index 251 then 16 else 8
          let width := bif wide then 11 else 8
          let unit := Nat.add index (Nat.shiftLeft (bits w digits) width)
          force (Nat.add out (Nat.shiftLeft unit pos)) fun out =>
            rush wide next k pending
              (Nat.shiftRight w digits) (Nat.add pos (Nat.add width digits)) out
      else
        rush wide next k (if tag == 0 then pending else Nat.add pending 2) w pos out
private def sideWord : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, n, _, acc => (acc, n)
  | k + 1, n, pos, acc =>
    force n fun n =>
    match index1 n with
    | (j, w) =>
      let digits := bif Nat.ble j 864 then 8 else bif Nat.ble j 1237 then 16 else 24
      let unit := Nat.add j (Nat.shiftLeft (bits w digits) 11)
      force (Nat.add acc (Nat.shiftLeft unit pos)) fun out =>
        sideWord k (Nat.shiftRight w digits) (Nat.add pos (Nat.add 11 digits)) out
private def readq (x : Nat) (s : List gXp) : State gXp :=
  match field0 x with
  | (h, w) =>
    match rush true index0 2069 1 w 0 0 with
    | (a, w) =>
      force (bits w 7) fun count =>
        match sideWord count (Nat.shiftRight w 7) 7 count with
        | (l, w) =>
          match rush false index2 113 1 w 0 0 with
          | (r, w) => (w, gXp.q h a l r :: s)
private def step (n : Nat) (s : List gXp) : State gXp :=
  force (bits n 3) fun t =>
    bif Nat.testBit t 0 then
      readq (Nat.shiftRight n 1) s
    else
      bif Nat.testBit t 1 then
        forkN gXp.d 0 8 (Nat.shiftRight n 2) s
      else
        bif Nat.testBit t 2 then
          forkN gXp.fork 0 11 (Nat.shiftRight n 3) s
        else
          ((Nat.shiftRight n 3), gXp.stop :: s)
def tree (k n : Nat) : gXp := (scan step k n []).headD gXp.stop
end aaa.aeP.FixedGridCompact20
end
noncomputable section
namespace aaa.aeP
open FixedTreeStream20
abbrev gridWord20 (k w : Nat) : gXp := FixedGridCompact20.tree k w
end aaa.aeP
end
