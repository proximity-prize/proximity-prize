import ProximityPrize.SubmissionLower.CoastQuintic18
import ProximityPrize.SubmissionLower.QuinticContact
import ProximityPrize.SubmissionLower.TernarySupply
import ProximityPrize.SubmissionLower.QuinticTopGridCJoin
import ProximityPrize.SubmissionLower.QuinticTopGridBJoin
import ProximityPrize.SubmissionLower.QuinticTopGridA0
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 44000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog.High17
open Atlas71.Physical.Mixed.Numeric
open Iris71.Geo.Radial.Quintic (drift depthTail DriftSums)
theorem tail37000:depthTail 37000 12145=0x3138d24bafc830 :=Kq
theorem tail52000:depthTail 52000 17068=0xbffe103f4308a6 :=Kq
theorem tail88021:depthTail 88021 28892=0x62835f7d7747b10 :=Kq
private theorem prefix1x5_52000_10401:DriftSums 52000 17068 2107664633 5 1 10401 0x6c2de9a637659e087367f0 0x42c20c488d3bcacd42ba22278:=
 DriftSums.extend (DriftSums.zero 52000 17068 2107664633 5 1) 10401 0x6c2de9a637659e087367f0 0x42c20c488d3bcacd42ba22278 Kq Kq
private theorem prefix1x5_88021_17605:DriftSums 88021 28892 2091702233 5 1 17605 0x37164c42cdb5ca91c3df0b8 0x3989cfc0f895c53101b038e218:=
 DriftSums.extend (DriftSums.zero 88021 28892 2091702233 5 1) 17605 0x37164c42cdb5ca91c3df0b8 0x3989cfc0f895c53101b038e218 Kq Kq
theorem drift12001:drift 88021 28892 2091702233 605000 5 1 1 17605=0x1f8f1b336040d839d63dfe2539a8:=DriftSums.close prefix1x5_88021_17605 Kq
def b12001:Book:=⟨Grid.plan12001,nat8,4808,2091702233,1,900,1075,801,0,730,0x1f8f1b336040d839d63dfe2539a8,0x62835f7d7747b10,0x139230d792f933245166de0,3225,0xbad42b31cd4f7e260801de0438⟩
theorem c12001:b12001.Checked:=⟨nas6,Grid.audit12001.audit,drift12001,tail88021,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift12004:drift 52000 17068 2107664633 357415 5 1 4 10401=0x23d4a560adb199f8dd7edd50bb0:=DriftSums.close prefix1x5_52000_10401 Kq
def b12004:Book:=⟨Grid.plan12004,nab0,2829,2107664633,1,900,1075,801,0,730,0x23d4a560adb199f8dd7edd50bb0,0xbffe103f4308a6,0x1848866f0d515170829806,3225,0xd3f5fe41f1702dee8b1b8cdfc⟩
theorem c12004:b12004.Checked:=⟨nab2,Grid.audit12004.audit,drift12004,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift12007:drift 52000 17068 2107664633 375138 5 1 7 10401=0x24e07424be6db918b0e788b4898:=DriftSums.close prefix1x5_52000_10401 Kq
def b12007:Book:=⟨Grid.plan12007,nab0,2829,2107664633,1,900,1075,801,0,730,0x24e07424be6db918b0e788b4898,0xbffe103f4308a6,0x19b5c8c14d847afa53169e,3225,0xd9fd80cceb506e08a37dffd60⟩
theorem c12007:b12007.Checked:=⟨nab2,Grid.audit12007.audit,drift12007,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift12010:drift 52000 17068 2107664633 357415 5 1 10 10401=0x22441916fa6233380dee8083ce0:=DriftSums.close prefix1x5_52000_10401 Kq
def b12010:Book:=⟨Grid.plan12010,nab0,2829,2107664633,1,900,1075,801,0,730,0x22441916fa6233380dee8083ce0,0xbffe103f4308a6,0x1a4d02aa99a15344049c78,3225,0xcbab93386e06f1c3b0429c014⟩
theorem c12010:b12010.Checked:=⟨nab2,Grid.audit12010.audit,drift12010,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift12012:drift 52000 17068 2107664633 339692 5 1 12 10401=0x1fea80157ee3e922383832753a0:=DriftSums.close prefix1x5_52000_10401 Kq
def b12012:Book:=⟨Grid.plan12012,nab0,2829,2107664633,1,900,1075,801,0,730,0x1fea80157ee3e922383832753a0,0xbffe103f4308a6,0x175895512e89d2b1848800,3225,0xbf022172a49f4e541bff68590⟩
theorem c12012:b12012.Checked:=⟨nab2,Grid.audit12012.audit,drift12012,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift12013:drift 52000 17068 2107664633 339692 5 1 13 10401=0x1fa7be093656ad576af57853128:=DriftSums.close prefix1x5_52000_10401 Kq
def b12013:Book:=⟨Grid.plan12013,nab0,2829,2107664633,1,900,1075,801,0,730,0x1fa7be093656ad576af57853128,0xbffe103f4308a6,0x1822422cdd3bdc5206f470,3225,0xbd59a5a3f0bd757ebd07382c8⟩
theorem c12013:b12013.Checked:=⟨nab2,Grid.audit12013.audit,drift12013,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift12014:drift 52000 17068 2107664633 339692 5 1 14 10401=0x1f64fbfcedc9718c9db2be30eb0:=DriftSums.close prefix1x5_52000_10401 Kq
def b12014:Book:=⟨Grid.plan12014,nab0,2829,2107664633,1,900,1075,801,0,730,0x1f64fbfcedc9718c9db2be30eb0,0xbffe103f4308a6,0x18ea73adda7e96df1dc2e0,3225,0xbbb129d53cdb9ca95e0f08000⟩
theorem c12014:b12014.Checked:=⟨nab2,Grid.audit12014.audit,drift12014,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift12015:drift 52000 17068 2107664633 339692 5 1 15 10401=0x1f2239f0a53c35c1d070040ec38:=DriftSums.close prefix1x5_52000_10401 Kq
def b12015:Book:=⟨Grid.plan12015,nab0,2829,2107664633,1,900,1075,801,0,730,0x1f2239f0a53c35c1d070040ec38,0xbffe103f4308a6,0x19b1bcb0e41e696623d95e,3225,0xba08ae0688f9c3d3ff16d7d38⟩
theorem c12015:b12015.Checked:=⟨nab2,Grid.audit12015.audit,drift12015,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift12016:drift 52000 17068 2107664633 339692 5 1 16 10401=0x1edf77e45caef9f7032d49ec9c0:=DriftSums.close prefix1x5_52000_10401 Kq
def b12016:Book:=⟨Grid.plan12016,nab0,2829,2107664633,1,900,1075,801,0,730,0x1edf77e45caef9f7032d49ec9c0,0xbffe103f4308a6,0x1a7b1245040c1e74e0d478,3225,0xb8603237d517eafea01ea7a70⟩
theorem c12016:b12016.Checked:=⟨nab2,Grid.audit12016.audit,drift12016,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
private theorem prefix901x5_37000_7401:DriftSums 37000 12145 2076055433 5 901 7401 0x1b4bcba9c65e675ea76d30 0xbfb1661a92380fc0871f582c:=
 DriftSums.extend (DriftSums.zero 37000 12145 2076055433 5 901) 7401 0x1b4bcba9c65e675ea76d30 0xbfb1661a92380fc0871f582c Kq Kq
theorem drift16601:drift 37000 12145 2076055433 254314 5 901 1 7401=0x692c9cf9c42e19fd3418bb0db4:=DriftSums.close prefix901x5_37000_7401 Kq
def b16601:Book:=⟨Grid.plan16601,naa8,2013,2076055433,901,3000,1075,801,0,770,0x692c9cf9c42e19fd3418bb0db4,0x3138d24bafc830,0x3d10d8fa8adffeb25faf8,3225,0x26ebc79c050923f85c3585754⟩
theorem c16601:b16601.Checked:=⟨naa9,Grid.audit16601.audit,drift16601,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift16604:drift 37000 12145 2076055433 254314 5 901 4 7401=0x66ed88c7747771cdf2835d0530:=DriftSums.close prefix901x5_37000_7401 Kq
def b16604:Book:=⟨Grid.plan16604,naa8,2013,2076055433,901,3000,1075,801,0,770,0x66ed88c7747771cdf2835d0530,0x3138d24bafc830,0x43f83cb55795b23af5470,3225,0x2607893f63800ded2c107d5b8⟩
theorem c16604:b16604.Checked:=⟨naa9,Grid.audit16604.audit,drift16604,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift16607:drift 37000 12145 2076055433 266925 5 901 7 7401=0x69ef1b66f127c61cdcbfb6c03c:=DriftSums.close prefix901x5_37000_7401 Kq
def b16607:Book:=⟨Grid.plan16607,naa8,2013,2076055433,901,3000,1075,801,0,770,0x69ef1b66f127c61cdcbfb6c03c,0x3138d24bafc830,0x4891d2368c69e924d7bea,3225,0x271cb29ae26031d69b1d82ae4⟩
theorem c16607:b16607.Checked:=⟨naa9,Grid.audit16607.audit,drift16607,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift16610:drift 37000 12145 2076055433 254314 5 901 10 7401=0x626f6062d50a216f6f58a0f428:=DriftSums.close prefix901x5_37000_7401 Kq
def b16610:Book:=⟨Grid.plan16610,naa8,2013,2076055433,901,3000,1075,801,0,770,0x626f6062d50a216f6f58a0f428,0x3138d24bafc830,0x4a4f6c8265722b384b618,3225,0x248b214fab9b93da867d6fdb4⟩
theorem c16610:b16610.Checked:=⟨naa9,Grid.audit16610.audit,drift16610,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift16612:drift 37000 12145 2076055433 241704 5 901 12 7401=0x5baf72109f287b3029d751ed70:=DriftSums.close prefix901x5_37000_7401 Kq
def b16612:Book:=⟨Grid.plan16612,naa8,2013,2076055433,901,3000,1075,801,0,770,0x5baf72109f287b3029d751ed70,0x3138d24bafc830,0x4260d8d2750142d333420,3225,0x2245af1074a9bdda373ab1950⟩
theorem c16612:b16612.Checked:=⟨naa9,Grid.audit16612.audit,drift16612,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift16613:drift 37000 12145 2076055433 241704 5 901 13 7401=0x5aefc0aa849643206950329544:=DriftSums.close prefix901x5_37000_7401 Kq
def b16613:Book:=⟨Grid.plan16613,naa8,2013,2076055433,901,3000,1075,801,0,770,0x5aefc0aa849643206950329544,0x3138d24bafc830,0x44a0b6d228c4bf7cd3d80,3225,0x21f99a46e97c0bd67c83aee1c⟩
theorem c16613:b16613.Checked:=⟨naa9,Grid.audit16613.audit,drift16613,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift16614:drift 37000 12145 2076055433 241704 5 901 14 7401=0x5a300f446a040b10a8c9133d18:=DriftSums.close prefix901x5_37000_7401 Kq
def b16614:Book:=⟨Grid.plan16614,naa8,2013,2076055433,901,3000,1075,801,0,770,0x5a300f446a040b10a8c9133d18,0x3138d24bafc830,0x46e6e6d5658a9a5d88e90,3225,0x21ad857d5e4e59d2c1ccac2e8⟩
theorem c16614:b16614.Checked:=⟨naa9,Grid.audit16614.audit,drift16614,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift16615:drift 37000 12145 2076055433 241704 5 901 15 7401=0x59705dde4f71d300e841f3e4ec:=DriftSums.close prefix901x5_37000_7401 Kq
def b16615:Book:=⟨Grid.plan16615,naa8,2013,2076055433,901,3000,1075,801,0,770,0x59705dde4f71d300e841f3e4ec,0x3138d24bafc830,0x4919b520ca31bd2db5a46,3225,0x216170b3d320a7cf0715a97b4⟩
theorem c16615:b16615.Checked:=⟨naa9,Grid.audit16615.audit,drift16615,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift16616:drift 37000 12145 2076055433 241704 5 901 16 7401=0x58b0ac7834df9af127bad48cc0:=DriftSums.close prefix901x5_37000_7401 Kq
def b16616:Book:=⟨Grid.plan16616,naa8,2013,2076055433,901,3000,1075,801,0,770,0x58b0ac7834df9af127bad48cc0,0x3138d24bafc830,0x4b6262263d8aea4717ac0,3225,0x21155bea47f2f5cb4c5ea6c80⟩
theorem c16616:b16616.Checked:=⟨naa9,Grid.audit16616.audit,drift16616,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
private theorem prefix3001x5_37000_7401:DriftSums 37000 12145 2021404433 5 3001 7401 0x1a86fa6e89ec76d3269b70 0xba130412025e994e3975481c:=
 DriftSums.extend (DriftSums.zero 37000 12145 2021404433 5 3001) 7401 0x1a86fa6e89ec76d3269b70 0xba130412025e994e3975481c Kq Kq
theorem drift20001:drift 37000 12145 2021404433 254314 5 3001 1 7401=0x66367a4664c0f638edf5748444:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20001:Book:=⟨Grid.plan20001,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x66367a4664c0f638edf5748444,0x3138d24bafc830,0x341a7250bd99350910878,3225,0x25c9af4418cf136e4cad1abd4⟩
theorem c20001:b20001.Checked:=⟨naa9,Grid.audit20001.audit,drift20001,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift20004:drift 37000 12145 2021404433 254314 5 3001 4 7401=0x6408413a2eb9da6d034914abf0:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20004:Book:=⟨Grid.plan20004,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x6408413a2eb9da6d034914abf0,0x3138d24bafc830,0x3af69ca9dda0641888d40,3225,0x24ec771af94cc97d210313af8⟩
theorem c20004:b20004.Checked:=⟨naa9,Grid.audit20004.audit,drift20004,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift20007:drift 37000 12145 2021404433 254314 5 3001 7 7401=0x61da082df8b2bea1189cb4d39c:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20007:Book:=⟨Grid.plan20007,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x61da082df8b2bea1189cb4d39c,0x3138d24bafc830,0x41abfc8d03200d61c9338,3225,0x240f3ef1d9ca7f8bf5590ca1c⟩
theorem c20007:b20007.Checked:=⟨naa9,Grid.audit20007.audit,drift20007,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift20010:drift 37000 12145 2021404433 241704 5 3001 10 7401=0x5a91226609c5d120211ca07868:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20010:Book:=⟨Grid.plan20010,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x5a91226609c5d120211ca07868,0x3138d24bafc830,0x3c0bd81eaf8822a5b90f0,3225,0x219122398ebcabe5e7964d644⟩
theorem c20010:b20010.Checked:=⟨naa9,Grid.audit20010.audit,drift20010,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift20012:drift 37000 12145 2021404433 241704 5 3001 12 7401=0x591cfc5de5c113ed84a9b5e830:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20012:Book:=⟨Grid.plan20012,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x591cfc5de5c113ed84a9b5e830,0x3138d24bafc830,0x4073dfe7a6af446099874,3225,0x20fda77379bb25451fcf9e05c⟩
theorem c20012:b20012.Checked:=⟨naa9,Grid.audit20012.audit,drift20012,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift20014:drift 37000 12145 2021404433 241704 5 3001 14 7401=0x57a8d655c1bc56bae836cb57f8:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20014:Book:=⟨Grid.plan20014,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x57a8d655c1bc56bae836cb57f8,0x3138d24bafc830,0x3e1de94967040a1fdd25c,3225,0x20b3ea106f3a61f4bbec46568⟩
theorem c20014:b20014.Checked:=⟨naa9,Grid.audit20014.audit,drift20014,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift20015:drift 37000 12145 2021404433 241704 5 3001 15 7401=0x56eec351afb9f82199fd560fdc:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20015:Book:=⟨Grid.plan20015,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x56eec351afb9f82199fd560fdc,0x3138d24bafc830,0x40534f44c18018443dc60,3225,0x206a2cad64b99ea45808eea74⟩
theorem c20015:b20015.Checked:=⟨naa9,Grid.audit20015.audit,drift20015,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift20016:drift 37000 12145 2021404433 241704 5 3001 16 7401=0x5634b04d9db799884bc3e0c7c0:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20016:Book:=⟨Grid.plan20016,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x5634b04d9db799884bc3e0c7c0,0x3138d24bafc830,0x42844c38693eb502ad600,3225,0x20206f4a5a38db53f42596f80⟩
theorem c20016:b20016.Checked:=⟨naa9,Grid.audit20016.audit,drift20016,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
private theorem prefix6001x5_37000_7401:DriftSums 37000 12145 1930319433 5 6001 7401 0x1941fa9758545aba099ff0 0xb0d837033525de3f9dba7d3c:=
 DriftSums.extend (DriftSums.zero 37000 12145 1930319433 5 6001) 7401 0x1941fa9758545aba099ff0 0xb0d837033525de3f9dba7d3c Kq Kq
theorem drift23001:drift 37000 12145 1930319433 254314 5 6001 1 7401=0x61528a1fcd14a0faf0bfa3ac24:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23001:Book:=⟨Grid.plan23001,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x61528a1fcd14a0faf0bfa3ac24,0x3138d24bafc830,0x2b215ad8042943f4e295c,3225,0x23e6315c39c3a28832c9be354⟩
theorem c23001:b23001.Checked:=⟨naa9,Grid.audit23001.audit,drift23001,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift23004:drift 37000 12145 1930319433 254314 5 6001 4 7401=0x5f40017ac3752f6031e6743470:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23004:Book:=⟨Grid.plan23004,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x5f40017ac3752f6031e6743470,0x3138d24bafc830,0x31355a738759dde17f940,3225,0x2314ae339da20217b9420e3b8⟩
theorem c23004:b23004.Checked:=⟨naa9,Grid.audit23004.audit,drift23004,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift23007:drift 37000 12145 1930319433 254314 5 6001 7 7401=0x5d2d78d5b9d5bdc5730d44bcbc:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23007:Book:=⟨Grid.plan23007,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x5d2d78d5b9d5bdc5730d44bcbc,0x3138d24bafc830,0x37af6aba503a50b63c528,3225,0x22432b0b018061a73fba5e41c⟩
theorem c23007:b23007.Checked:=⟨naa9,Grid.audit23007.audit,drift23007,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift23010:drift 37000 12145 1930319433 241704 5 6001 10 7401=0x563ecc371d49610db465fd1928:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23010:Book:=⟨Grid.plan23010,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x563ecc371d49610db465fd1928,0x3138d24bafc830,0x32daf4ba21d40e4b923d0,3225,0x1fe56a2e27900ff32ba8a1e84⟩
theorem c23010:b23010.Checked:=⟨naa9,Grid.audit23010.audit,drift23010,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift23012:drift 37000 12145 1930319433 241704 5 6001 12 7401=0x54dd1bc916df1551352a881eb0:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23012:Book:=⟨Grid.plan23012,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x54dd1bc916df1551352a881eb0,0x3138d24bafc830,0x371d5072bd4147553a0a0,3225,0x1f59bd686a244fa82ff8d741c⟩
theorem c23012:b23012.Checked:=⟨naa9,Grid.audit23012.audit,drift23012,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift23014:drift 37000 12145 1930319433 229093 5 6001 14 7401=0x4e9f2e1f82f086235b66f15868:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23014:Book:=⟨Grid.plan23014,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x4e9f2e1f82f086235b66f15868,0x3138d24bafc830,0x375f22a68229acd1c1a50,3225,0x1d41c97827e07a53e09dbd520⟩
theorem c23014:b23014.Checked:=⟨naa9,Grid.audit23014.audit,drift23014,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift23015:drift 37000 12145 1930319433 229093 5 6001 15 7401=0x4dee55e87fbb60451bc936db2c:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23015:Book:=⟨Grid.plan23015,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x4dee55e87fbb60451bc936db2c,0x3138d24bafc830,0x395d8cd364f7865e3a024,3225,0x1cfbf315492a9a2e62c5d7fec⟩
theorem c23015:b23015.Checked:=⟨naa9,Grid.audit23015.audit,drift23015,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift23016:drift 37000 12145 1930319433 229093 5 6001 16 7401=0x4d3d7db17c863a66dc2b7c5df0:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23016:Book:=⟨Grid.plan23016,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x4d3d7db17c863a66dc2b7c5df0,0x3138d24bafc830,0x3b7c64900ac893114af14,3225,0x1cb61cb26a74ba08e4edf2ab8⟩
theorem c23016:b23016.Checked:=⟨naa9,Grid.audit23016.audit,drift23016,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem rows1:Row 1075 1256 801 0 730 1 900 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single c12001) (Row.single c12004)) (Row.extend 9 (Row.single c12007) (Row.single c12010))) (Row.extend 13 (Row.extend 12 (Row.single c12012) (Row.single c12013)) (Row.extend 14 (Row.single c12014) (Row.extend 15 (Row.single c12015) (Row.single c12016)))))
theorem rows901:Row 1075 1256 801 0 770 901 3000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single c16601) (Row.single c16604)) (Row.extend 9 (Row.single c16607) (Row.single c16610))) (Row.extend 13 (Row.extend 12 (Row.single c16612) (Row.single c16613)) (Row.extend 14 (Row.single c16614) (Row.extend 15 (Row.single c16615) (Row.single c16616)))))
theorem rows3001:Row 1075 1256 801 0 830 3001 6000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single c20001) (Row.single c20004)) (Row.extend 9 (Row.single c20007) (Row.single c20010))) (Row.extend 14 (Row.extend 13 (Row.single c20012) (Row.single c20014)) (Row.extend 15 (Row.single c20015) (Row.single c20016))))
theorem rows6001:Row 1075 1256 801 0 919 6001 11000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single c23001) (Row.single c23004)) (Row.extend 9 (Row.single c23007) (Row.single c23010))) (Row.extend 14 (Row.extend 13 (Row.single c23012) (Row.single c23014)) (Row.extend 15 (Row.single c23015) (Row.single c23016))))
theorem lookup{a b:ℕ}(ha:0<a)(ha':a≤11000)
  (hb:1≤b)(hb':b≤16):
  ∃r:Book,r.Checked∧r.lo=1075∧r.p.top=1256∧r.simple=801∧r.save=0 ∧
   r.fee=Quintic.Catalog.charge true a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold Quintic.Catalog.charge
 rw[if_neg (show ¬ 80<b by omega)]
 by_cases h:a≤900
 · rw[if_pos h]
   exact rows1 a b ha h hb hb'
 rw[if_neg h]
 by_cases j:a≤3000
 · rw[if_pos j]
   exact rows901 a b (by omega) j hb hb'
 rw[if_neg j]
 by_cases t:a≤6000
 · rw[if_pos t]
   exact rows3001 a b (by omega) t hb hb'
 rw[if_neg t]
 exact rows6001 a b (by omega) ha' hb hb'
noncomputable section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}{peak:Bool}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
theorem price(hor:Orthogonal4 F H)
  (hl:1075≤h)(hu:h≤1256)(hm':m≤h)(hm:801≤ m)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(hb':planeB F≤16)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<Quintic.Catalog.charge true (planeA F) (planeB F)*0x5af3107a4000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=lookup ha ha' hb hb'
 have win:b.Window (planeA F) (planeB F) h m:=⟨by omega,by omega,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h):=by
  unfold Book.tangent Book.breadth
  apply lif<;>omega
 rw[←h₄]
 apply Book.label_bound hor hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
 apply hw.trans
 have hprice:=naR0 hi
 unfold rate
 gcongr
end
end Iris71.Geo.Radial.Quintic.Wide.Catalog.High17
namespace Iris71.Geo.Radial.Quintic.Ternary.Wide.Catalog.High17
open Atlas71.Physical.Mixed.Numeric
open Iris71.Geo.Radial.Quintic (drift depthTail DriftSums)
theorem tail37000:depthTail 37000 12145=0x3138d24bafc830 :=Kq
theorem tail52000:depthTail 52000 17068=0xbffe103f4308a6 :=Kq
theorem tail88021:depthTail 88021 28892=0x62835f7d7747b10 :=Kq
private theorem prefix1x5_52000_10401:DriftSums 52000 17068 2107664633 5 1 10401 0x6c2de9a637659e087367f0 0x42c20c488d3bcacd42ba22278:=
 DriftSums.extend (DriftSums.zero 52000 17068 2107664633 5 1) 10401 0x6c2de9a637659e087367f0 0x42c20c488d3bcacd42ba22278 Kq Kq
private theorem prefix1x5_88021_17605:DriftSums 88021 28892 2091702233 5 1 17605 0x37164c42cdb5ca91c3df0b8 0x3989cfc0f895c53101b038e218:=
 DriftSums.extend (DriftSums.zero 88021 28892 2091702233 5 1) 17605 0x37164c42cdb5ca91c3df0b8 0x3989cfc0f895c53101b038e218 Kq Kq
theorem drift12001:drift 52000 17068 2107664633 375138 5 1 1 10401=0x2671006e71bd1fd98077e581768:=DriftSums.close prefix1x5_52000_10401 Kq
def b12001:Book:=⟨Grid.plan12001,nab0,2829,2107664633,1,900,1075,801,0,730,0x2671006e71bd1fd98077e581768,0xbffe103f4308a6,0x1a261bf696aa43d96861f4,3225,0xc53d311b6dea13557f604308d⟩
theorem c12001:b12001.Checked:=⟨nab2,Grid.audit12001.audit,drift12001,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift12004:drift 52000 17068 2107664633 392861 5 1 4 10401=0x277ccf3282793ef953e090e5450:=DriftSums.close prefix1x5_52000_10401 Kq
def b12004:Book:=⟨Grid.plan12004,nab0,2829,2107664633,1,900,1075,801,0,730,0x277ccf3282793ef953e090e5450,0xbffe103f4308a6,0x1b876122b861e203381118,3225,0xc9d32ad299afa4ef509aef8ad⟩
theorem c12004:b12004.Checked:=⟨nab2,Grid.audit12004.audit,drift12004,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift12007:drift 52000 17068 2107664633 392861 5 1 7 10401=0x26b4890da8d18b98ec18627ece8:=DriftSums.close prefix1x5_52000_10401 Kq
def b12007:Book:=⟨Grid.plan12007,nab0,2829,2107664633,1,900,1075,801,0,730,0x26b4890da8d18b98ec18627ece8,0xbffe103f4308a6,0x1dde47f937c46a6a6dc288,3225,0xc4db91da02dc8f44e9f09cb84⟩
theorem c12007:b12007.Checked:=⟨nab2,Grid.audit12007.audit,drift12007,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift12010:drift 52000 17068 2107664633 375138 5 1 10 10401=0x24182dffe4c605b8491f5a4e130:=DriftSums.close prefix1x5_52000_10401 Kq
def b12010:Book:=⟨Grid.plan12010,nab0,2829,2107664633,1,900,1075,801,0,730,0x24182dffe4c605b8491f5a4e130,0xbffe103f4308a6,0x1e59eb41f5d68b00ea414c,3225,0xb7fe43d9dbb72ee46d9a10d75⟩
theorem c12010:b12010.Checked:=⟨nab2,Grid.audit12010.audit,drift12010,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift12012:drift 52000 17068 2107664633 357415 5 1 12 10401=0x21be94fe6947bba273690c3f7f0:=DriftSums.close prefix1x5_52000_10401 Kq
def b12012:Book:=⟨Grid.plan12012,nab0,2829,2107664633,1,900,1075,801,0,730,0x21be94fe6947bba273690c3f7f0,0xbffe103f4308a6,0x1b25cda229bba3be998a2a,3225,0xacc8d381e6d82b12137c4b3c9⟩
theorem c12012:b12012.Checked:=⟨nab2,Grid.audit12012.audit,drift12012,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift12013:drift 52000 17068 2107664633 357415 5 1 13 10401=0x217bd2f220ba7fd7a626521d578:=DriftSums.close prefix1x5_52000_10401 Kq
def b12013:Book:=⟨Grid.plan12013,nab0,2829,2107664633,1,900,1075,801,0,730,0x217bd2f220ba7fd7a626521d578,0xbffe103f4308a6,0x1bee35a6c5f3fddb038f00,3225,0xab20f5d9b491ce83f14384f66⟩
theorem c12013:b12013.Checked:=⟨nab2,Grid.audit12013.audit,drift12013,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift12014:drift 52000 17068 2107664633 357415 5 1 14 10401=0x213910e5d82d440cd8e397fb300:=DriftSums.close prefix1x5_52000_10401 Kq
def b12014:Book:=⟨Grid.plan12014,nab0,2829,2107664633,1,900,1075,801,0,730,0x213910e5d82d440cd8e397fb300,0xbffe103f4308a6,0x1cb57d6b86092d4afb10e1,3225,0xa9791831824b71f5cf0abeb03⟩
theorem c12014:b12014.Checked:=⟨nab2,Grid.audit12014.audit,drift12014,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift12015:drift 52000 17068 2107664633 339692 5 1 15 10401=0x1f2239f0a53c35c1d070040ec38:=DriftSums.close prefix1x5_52000_10401 Kq
def b12015:Book:=⟨Grid.plan12015,nab0,2829,2107664633,1,900,1075,801,0,730,0x1f2239f0a53c35c1d070040ec38,0xbffe103f4308a6,0x1b8f865a82d60c903ee5a5,3225,0x9e43a7d98d6c6e2374ecf9157⟩
theorem c12015:b12015.Checked:=⟨nab2,Grid.audit12015.audit,drift12015,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift12016:drift 88021 28892 2091702233 600000 5 1 16 17605=0x1becc94efa23f5423035110a7080:=DriftSums.close prefix1x5_88021_17605 Kq
def b12016:Book:=⟨Grid.plan12016,nat8,4808,2091702233,1,900,1075,801,0,730,0x1becc94efa23f5423035110a7080,0x62835f7d7747b10,0x19064b03b2bcda512d40000,3225,0x8db8f4e9033462e97570a94e70⟩
theorem c12016:b12016.Checked:=⟨nas6,Grid.audit12016.audit,drift12016,tail88021,by decide+kernel,by decide+kernel,by decide+kernel⟩
private theorem prefix901x5_37000_7401:DriftSums 37000 12145 2076055433 5 901 7401 0x1b4bcba9c65e675ea76d30 0xbfb1661a92380fc0871f582c:=
 DriftSums.extend (DriftSums.zero 37000 12145 2076055433 5 901) 7401 0x1b4bcba9c65e675ea76d30 0xbfb1661a92380fc0871f582c Kq Kq
private theorem nv2x:DriftSums 52000 17068 2053900433 5 901 10401 0x694d9450f9b60156082310 0x40f032154c4768833a9ee8bf8:=
 DriftSums.extend (DriftSums.zero 52000 17068 2053900433 5 901) 10401 0x694d9450f9b60156082310 0x40f032154c4768833a9ee8bf8 Kq Kq
theorem drift16601:drift 37000 12145 2076055433 266925 5 901 1 7401=0x6e6d43cb9095167b5fea72d144:=DriftSums.close prefix901x5_37000_7401 Kq
def b16601:Book:=⟨Grid.plan16601,naa8,2013,2076055433,901,3000,1075,801,0,770,0x6e6d43cb9095167b5fea72d144,0x3138d24bafc830,0x4811f0764843886e0313a,3225,0x23617dbe9d2f9d17f0fee5c15⟩
theorem c16601:b16601.Checked:=⟨naa9,Grid.audit16601.audit,drift16601,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift16604:drift 37000 12145 2076055433 279536 5 901 4 7401=0x716ed66b0d456aca4a26cc8c50:=DriftSums.close prefix901x5_37000_7401 Kq
def b16604:Book:=⟨Grid.plan16604,naa8,2013,2076055433,901,3000,1075,801,0,770,0x716ed66b0d456aca4a26cc8c50,0x3138d24bafc830,0x4c7ae753909e8a09c67b8,3225,0x243456751affea1c751eb4bac⟩
theorem c16604:b16604.Checked:=⟨naa9,Grid.audit16604.audit,drift16604,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift16607:drift 37000 12145 2076055433 279536 5 901 7 7401=0x6f2fc238bd8ec29b08916e83cc:=DriftSums.close prefix901x5_37000_7401 Kq
def b16607:Book:=⟨Grid.plan16607,naa8,2013,2076055433,901,3000,1075,801,0,770,0x6f2fc238bd8ec29b08916e83cc,0x3138d24bafc830,0x534618ec13f6511ff2080,3225,0x23507e80c6db6cc641563889a⟩
theorem c16607:b16607.Checked:=⟨naa9,Grid.audit16607.audit,drift16607,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift16610:drift 52000 17068 2053900433 375138 5 901 10 10401=0x2322f2628dc5583ffd2dc728470:=DriftSums.close nv2x Kq
def b16610:Book:=⟨Grid.plan16610,nab0,2829,2053900433,901,3000,1075,801,0,770,0x2322f2628dc5583ffd2dc728470,0xbffe103f4308a6,0x1aaa18e622660fe0a52540,3225,0xb2c308b697fc4e7818d31e5b1⟩
theorem c16610:b16610.Checked:=⟨nab2,Grid.audit16610.audit,drift16610,tail52000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift16612:drift 37000 12145 2076055433 254314 5 901 12 7401=0x60effd969fe5b14fee4a6243d0:=DriftSums.close prefix901x5_37000_7401 Kq
def b16612:Book:=⟨Grid.plan16612,naa8,2013,2076055433,901,3000,1075,801,0,770,0x60effd969fe5b14fee4a6243d0,0x3138d24bafc830,0x4c39aa2cac7fed3f97c9c,3225,0x1eff4536cecd5aba9dbd26036⟩
theorem c16612:b16612.Checked:=⟨naa9,Grid.audit16612.audit,drift16612,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift16613:drift 37000 12145 2076055433 254314 5 901 13 7401=0x60304c30855379402dc342eba4:=DriftSums.close prefix901x5_37000_7401 Kq
def b16613:Book:=⟨Grid.plan16613,naa8,2013,2076055433,901,3000,1075,801,0,770,0x60304c30855379402dc342eba4,0x3138d24bafc830,0x4e7482e10625869b5f596,3225,0x1eb35290081686488c7a51f30⟩
theorem c16613:b16613.Checked:=⟨naa9,Grid.audit16613.audit,drift16613,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift16614:drift 37000 12145 2076055433 254314 5 901 14 7401=0x5f709aca6ac141306d3c239378:=DriftSums.close prefix901x5_37000_7401 Kq
def b16614:Book:=⟨Grid.plan16614,naa8,2013,2076055433,901,3000,1075,801,0,770,0x5f709aca6ac141306d3c239378,0x3138d24bafc830,0x50b938b7d3f43006d3600,3225,0x1e675fe9415fb1d67b377de2a⟩
theorem c16614:b16614.Checked:=⟨naa9,Grid.audit16614.audit,drift16614,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift16615:drift 37000 12145 2076055433 254314 5 901 15 7401=0x5eb0e964502f0920acb5043b4c:=DriftSums.close prefix901x5_37000_7401 Kq
def b16615:Book:=⟨Grid.plan16615,naa8,2013,2076055433,901,3000,1075,801,0,770,0x5eb0e964502f0920acb5043b4c,0x3138d24bafc830,0x52f50fb8c6f9093a52240,3225,0x1e1b6d427aa8dd6469f4a9d24⟩
theorem c16615:b16615.Checked:=⟨naa9,Grid.audit16615.audit,drift16615,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift16616:drift 37000 12145 2076055433 254314 5 901 16 7401=0x5df137fe359cd110ec2de4e320:=DriftSums.close prefix901x5_37000_7401 Kq
def b16616:Book:=⟨Grid.plan16616,naa8,2013,2076055433,901,3000,1075,801,0,770,0x5df137fe359cd110ec2de4e320,0x3138d24bafc830,0x4d5a0cb0cc91edb8d1700,3225,0x1dcf7a9bb3f208f258b1d5c1e⟩
theorem c16616:b16616.Checked:=⟨naa9,Grid.audit16616.audit,drift16616,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
private theorem prefix3001x5_37000_7401:DriftSums 37000 12145 2021404433 5 3001 7401 0x1a86fa6e89ec76d3269b70 0xba130412025e994e3975481c:=
 DriftSums.extend (DriftSums.zero 37000 12145 2021404433 5 3001) 7401 0x1a86fa6e89ec76d3269b70 0xba130412025e994e3975481c Kq Kq
theorem drift20001:drift 37000 12145 2021404433 266925 5 3001 1 7401=0x6b514189181551da719c4fa294:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20001:Book:=⟨Grid.plan20001,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x6b514189181551da719c4fa294,0x3138d24bafc830,0x3e98dcde3273446b014c8,3225,0x22560304118d2540b56a6ffad⟩
theorem c20001:b20001.Checked:=⟨naa9,Grid.audit20001.audit,drift20001,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift20004:drift 37000 12145 2021404433 266925 5 3001 4 7401=0x6923087ce20e360e86efefca40:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20004:Book:=⟨Grid.plan20004,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x6923087ce20e360e86efefca40,0x3138d24bafc830,0x4553d72824efdbc2fab84,3225,0x217956138a3dde004601fcb4b⟩
theorem c20004:b20004.Checked:=⟨naa9,Grid.audit20004.audit,drift20004,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift20007:drift 37000 12145 2021404433 279536 5 3001 7 7401=0x6c0f96b35f5b75e41fea6b103c:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20007:Book:=⟨Grid.plan20007,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x6c0f96b35f5b75e41fea6b103c,0x3138d24bafc830,0x493f1b1d3e5763b81c5e8,3225,0x22465ffc837ea2d0c7f4e7c2a⟩
theorem c20007:b20007.Checked:=⟨naa9,Grid.audit20007.audit,drift20007,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift20010:drift 37000 12145 2021404433 266925 5 3001 10 7401=0x64c6966475fffe76b197301998:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20010:Book:=⟨Grid.plan20010,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x64c6966475fffe76b197301998,0x3138d24bafc830,0x4b04bafc633d5079e92b6,3225,0x20098b2d5364673f8c53e73fd⟩
theorem c20010:b20010.Checked:=⟨naa9,Grid.audit20010.audit,drift20010,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift20012:drift 37000 12145 2021404433 266925 5 3001 12 7401=0x6352705c51fb41441524458960:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20012:Book:=⟨Grid.plan20012,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x6352705c51fb41441524458960,0x3138d24bafc830,0x4761ab027824418fc4980,3225,0x1f766d37a3da37bf420e45111⟩
theorem c20012:b20012.Checked:=⟨naa9,Grid.audit20012.audit,drift20012,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift20014:drift 37000 12145 2021404433 254314 5 3001 14 7401=0x5cc383117aa2286ff50a7fdad8:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20014:Book:=⟨Grid.plan20014,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x5cc383117aa2286ff50a7fdad8,0x3138d24bafc830,0x4764383c6d806edb5a9f8,3225,0x1d8327634b8513ee2b9015a5a⟩
theorem c20014:b20014.Checked:=⟨naa9,Grid.audit20014.audit,drift20014,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift20015:drift 37000 12145 2021404433 254314 5 3001 15 7401=0x5c09700d689fc9d6a6d10a92bc:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20015:Book:=⟨Grid.plan20015,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x5c09700d689fc9d6a6d10a92bc,0x3138d24bafc830,0x498e6b7e644c2b54a4dc0,3225,0x1d39986873bffc2e066d448e4⟩
theorem c20015:b20015.Checked:=⟨naa9,Grid.audit20015.audit,drift20015,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift20016:drift 37000 12145 2021404433 254314 5 3001 16 7401=0x5b4f5d09569d6b3d5897954aa0:=DriftSums.close prefix3001x5_37000_7401 Kq
def b20016:Book:=⟨Grid.plan20016,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x5b4f5d09569d6b3d5897954aa0,0x3138d24bafc830,0x4bb5b3ed6350d3ad5d578,3225,0x1cf0096d9bfae46de14a7376e⟩
theorem c20016:b20016.Checked:=⟨naa9,Grid.audit20016.audit,drift20016,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
private theorem prefix6001x5_37000_7401:DriftSums 37000 12145 1930319433 5 6001 7401 0x1941fa9758545aba099ff0 0xb0d837033525de3f9dba7d3c:=
 DriftSums.extend (DriftSums.zero 37000 12145 1930319433 5 6001) 7401 0x1941fa9758545aba099ff0 0xb0d837033525de3f9dba7d3c Kq Kq
theorem drift23001:drift 37000 12145 1930319433 266925 5 6001 1 7401=0x662ec75b5a98e46c4b47c577f4:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23001:Book:=⟨Grid.plan23001,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x662ec75b5a98e46c4b47c577f4,0x3138d24bafc830,0x347221c0096701d4b406e,3225,0x20983677d37e5d84a77301055⟩
theorem c23001:b23001.Checked:=⟨naa9,Grid.audit23001.audit,drift23001,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift23004:drift 37000 12145 1930319433 266925 5 6001 4 7401=0x641c3eb650f972d18c6e960040:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23004:Book:=⟨Grid.plan23004,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x641c3eb650f972d18c6e960040,0x3138d24bafc830,0x3aee12a73d32d19c9fd38,3225,0x1fc77be2f6e7c5bdd4aa9c9c3⟩
theorem c23004:b23004.Checked:=⟨naa9,Grid.audit23004.audit,drift23004,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift23007:drift 37000 12145 1930319433 266925 5 6001 7 7401=0x6209b611475a0136cd9566888c:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23007:Book:=⟨Grid.plan23007,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x6209b611475a0136cd9566888c,0x3138d24bafc830,0x39cb40936d0ade82ed526,3225,0x1ef6c14e1a512df701e238331⟩
theorem c23007:b23007.Checked:=⟨naa9,Grid.audit23007.audit,drift23007,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift23010:drift 37000 12145 1930319433 254314 5 6001 10 7401=0x5b1af030b0364c2ab434154508:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23010:Book:=⟨Grid.plan23010,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x5b1af030b0364c2ab434154508,0x3138d24bafc830,0x3be24c9f9cc4be9dc573e,3225,0x1cd783c38e59f9dc7996cc53c⟩
theorem c23010:b23010.Checked:=⟨naa9,Grid.audit23010.audit,drift23010,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift23012:drift 37000 12145 1930319433 254314 5 6001 12 7401=0x59b93fc2a9cc006e34f8a04a90:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23012:Book:=⟨Grid.plan23012,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x59b93fc2a9cc006e34f8a04a90,0x3138d24bafc830,0x3ffabfd3ad2b42ad42eaa,3225,0x1c4c5cb5a5f594ad426689630⟩
theorem c23012:b23012.Checked:=⟨naa9,Grid.audit23012.audit,drift23012,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift23014:drift 37000 12145 1930319433 241704 5 6001 14 7401=0x537b6b5b1074c994b5ef132438:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23014:Book:=⟨Grid.plan23014,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x537b6b5b1074c994b5ef132438,0x3138d24bafc830,0x38ffec163ad9cd6651498,3225,0x1a72bae5fdf6824ada7254624⟩
theorem c23014:b23014.Checked:=⟨naa9,Grid.audit23014.audit,drift23014,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift23015:drift 37000 12145 1930319433 241704 5 6001 15 7401=0x52ca93240d3fa3b6765158a6fc:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23015:Book:=⟨Grid.plan23015,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x52ca93240d3fa3b6765158a6fc,0x3138d24bafc830,0x3b21d188905fb6ca8abf0,3225,0x1a2d275f09c44fb33eda32e9e⟩
theorem c23015:b23015.Checked:=⟨naa9,Grid.audit23015.audit,drift23015,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem drift23016:drift 37000 12145 1930319433 241704 5 6001 16 7401=0x5219baed0a0a7dd836b39e29c0:=DriftSums.close prefix6001x5_37000_7401 Kq
def b23016:Book:=⟨Grid.plan23016,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x5219baed0a0a7dd836b39e29c0,0x3138d24bafc830,0x3d280f95c8a0001e045e0,3225,0x19e793d815921d1ba34211718⟩
theorem c23016:b23016.Checked:=⟨naa9,Grid.audit23016.audit,drift23016,tail37000,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem rows1:Row 1075 1256 801 0 730 1 900 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single c12001) (Row.single c12004)) (Row.extend 9 (Row.single c12007) (Row.single c12010))) (Row.extend 13 (Row.extend 12 (Row.single c12012) (Row.single c12013)) (Row.extend 14 (Row.single c12014) (Row.extend 15 (Row.single c12015) (Row.single c12016)))))
theorem rows901:Row 1075 1256 801 0 770 901 3000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single c16601) (Row.single c16604)) (Row.extend 9 (Row.single c16607) (Row.single c16610))) (Row.extend 13 (Row.extend 12 (Row.single c16612) (Row.single c16613)) (Row.extend 14 (Row.single c16614) (Row.extend 15 (Row.single c16615) (Row.single c16616)))))
theorem rows3001:Row 1075 1256 801 0 830 3001 6000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single c20001) (Row.single c20004)) (Row.extend 9 (Row.single c20007) (Row.single c20010))) (Row.extend 14 (Row.extend 13 (Row.single c20012) (Row.single c20014)) (Row.extend 15 (Row.single c20015) (Row.single c20016))))
theorem rows6001:Row 1075 1256 801 0 919 6001 11000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single c23001) (Row.single c23004)) (Row.extend 9 (Row.single c23007) (Row.single c23010))) (Row.extend 14 (Row.extend 13 (Row.single c23012) (Row.single c23014)) (Row.extend 15 (Row.single c23015) (Row.single c23016))))
theorem lookup{a b:ℕ}(ha:0<a)(ha':a≤11000)
  (hb:1≤b)(hb':b≤16):
  ∃r:Book,r.Checked∧r.lo=1075∧r.p.top=1256∧r.simple=801∧r.save=0 ∧
   r.fee=Quintic.Catalog.charge true a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold Quintic.Catalog.charge
 rw[if_neg (show ¬ 80<b by omega)]
 by_cases h:a≤900
 · rw[if_pos h]
   exact rows1 a b ha h hb hb'
 rw[if_neg h]
 by_cases j:a≤3000
 · rw[if_pos j]
   exact rows901 a b (by omega) j hb hb'
 rw[if_neg j]
 by_cases t:a≤6000
 · rw[if_pos t]
   exact rows3001 a b (by omega) t hb hb'
 rw[if_neg t]
 exact rows6001 a b (by omega) ha' hb hb'
noncomputable section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}{peak:Bool}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
theorem price(hor:Orthogonal F H)
  (hl:1075≤h)(hu:h≤1256)(hm':m≤h)(hm:801≤ m)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(hb':planeB F≤16)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<Quintic.Catalog.charge true (planeA F) (planeB F)*0x5af3107a4000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=lookup ha ha' hb hb'
 have win:b.Window (planeA F) (planeB F) h m:=⟨by omega,by omega,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h):=by
  unfold Book.tangent Book.breadth
  apply lif<;>omega
 rw[←h₄]
 apply Book.label_bound hor hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
 apply hw.trans
 have hprice:=naR0 hi
 unfold rate
 gcongr
end
end Iris71.Geo.Radial.Quintic.Ternary.Wide.Catalog.High17
namespace Iris71.Geo.Radial.Quintic.Uniform.Catalog.High17
open Atlas71.Physical.Mixed.Numeric
open Iris71.Geo.Radial.Quintic (drift depthTail DriftSums)
theorem tail37000:depthTail 37000 12145=0x3138d24bafc830 :=Kq
theorem tail52000:depthTail 52000 17068=0xbffe103f4308a6 :=Kq
theorem tail88021:depthTail 88021 28892=0x62835f7d7747b10 :=Kq
private theorem nv10:DriftSums 37000 12145 2114311133 5 1 3668 0x1872c03689892ded946f10 0x86f01914cc3f501783045f58:=
 DriftSums.extend (DriftSums.zero 37000 12145 2114311133 5 1) 3668 0x1872c03689892ded946f10 0x86f01914cc3f501783045f58 Kq Kq
private theorem ne6t:DriftSums 88021 28892 2091702233 5 1 9421 0x31dc47944d82edd726ed480 0x2aede0ccab71741dc403f9bbf8:=
 DriftSums.extend (DriftSums.zero 88021 28892 2091702233 5 1) 9421 0x31dc47944d82edd726ed480 0x2aede0ccab71741dc403f9bbf8 Kq Kq
private theorem nv11:DriftSums 88021 28892 2091702233 5 1 10529 0x33b599f068e018bf4573850 0x2f6b84b8880375e849a3bff700:=
 DriftSums.extend ne6t 1108 0x1d9525c1b5d2ae81e863d0 0x47da3ebdc9201ca859fc63b08 Kq Kq
theorem nmQ7:drift 88021 28892 2091702233 179000 5 1 17 10530=0x5ad9ee090a6f2750de3ba175a80:=DriftSums.close nv11 Kq
def b12017:Book:=⟨Grid.nak7,nat8,4808,2091702233,1,900,1075,801,0,730,0x5ad9ee090a6f2750de3ba175a80,0x62835f7d7747b10,0x47e7cd1e35958a29166c50⟩
theorem c12017:b12017.Checked:=⟨nas6,Grid.ngi1.audit,nmQ7,tail88021,by decide+kernel⟩
theorem nmQ8:drift 88021 28892 2091702233 179000 5 1 19 9422=0x5534e4ae8c7eba2b2595aef0898:=DriftSums.close ne6t Kq
def b12019:Book:=⟨Grid.na6j,nat8,4808,2091702233,1,900,1075,801,0,730,0x5534e4ae8c7eba2b2595aef0898,0x62835f7d7747b10,0x50f96f1a3059ab8753eba8⟩
theorem c12019:b12019.Checked:=⟨nas6,Grid.ngi2.audit,nmQ8,tail88021,by decide+kernel⟩
theorem nmQ9:drift 37000 12145 2114311133 80708 5 1 22 3669=0x12830ed6602ae311837db5feb0:=DriftSums.close nv10 Kq
def b12022:Book:=⟨Grid.nbr8,naa8,2013,2114311133,1,900,1075,801,0,730,0x12830ed6602ae311837db5feb0,0x3138d24bafc830,0x1a9e64599e56f3f17ffc0⟩
theorem c12022:b12022.Checked:=⟨naa9,Grid.ngi3.audit,nmQ9,tail37000,by decide+kernel⟩
private theorem ne7Z:DriftSums 37000 12145 2076055433 5 901 3668 0x17fdbe14633c548dac5990 0x845ffef99e7111828184b278:=
 DriftSums.extend (DriftSums.zero 37000 12145 2076055433 5 901) 3668 0x17fdbe14633c548dac5990 0x845ffef99e7111828184b278 Kq Kq
private theorem nv2w:DriftSums 37000 12145 2076055433 5 901 3960 0x18b58ffec8c696ea6a94d8 0x8f10179d86e1eabfa64f6ccc:=
 DriftSums.extend ne7Z 292 0xb7d1ea658a425cbe3b48 0xab018a3e870d93d24caba54 Kq Kq
private theorem nv2y:DriftSums 52000 17068 2053900433 5 901 6220 0x62dbdad2fbd4c5bb0dfb16 0x3588c026355500f106d57a928:=
 DriftSums.extend (DriftSums.zero 52000 17068 2053900433 5 901) 6220 0x62dbdad2fbd4c5bb0dfb16 0x3588c026355500f106d57a928 Kq Kq
theorem nmR0:drift 52000 17068 2053900433 105747 5 901 17 6221=0x66a2ba2f0544a2c95b2d49e4fa:=DriftSums.close nv2y Kq
def b16617:Book:=⟨Grid.naH9,nab0,2829,2053900433,901,3000,1075,801,0,770,0x66a2ba2f0544a2c95b2d49e4fa,0xbffe103f4308a6,0x4de40159395a6bab17dcb⟩
theorem c16617:b16617.Checked:=⟨nab2,Grid.ngn0.audit,nmR0,tail52000,by decide+kernel⟩
theorem nmR1:drift 37000 12145 2076055433 75243 5 901 19 3961=0x11c04ab919aad49a9bd44cc724:=DriftSums.close nv2w Kq
def b16619:Book:=⟨Grid.nbw5,naa8,2013,2076055433,901,3000,1075,801,0,770,0x11c04ab919aad49a9bd44cc724,0x3138d24bafc830,0xfdf7435ed16173e9aebc⟩
theorem c16619:b16619.Checked:=⟨naa9,Grid.ngn1.audit,nmR1,tail37000,by decide+kernel⟩
theorem nmR2:drift 37000 12145 2076055433 80708 5 901 22 3669=0x122b58601fe7e08f919294a3f0:=DriftSums.close ne7Z Kq
def b16622:Book:=⟨Grid.nbw6,naa8,2013,2076055433,901,3000,1075,801,0,770,0x122b58601fe7e08f919294a3f0,0x3138d24bafc830,0x19e9bf3adc475abdb9390⟩
theorem c16622:b16622.Checked:=⟨naa9,Grid.ngn2.audit,nmR2,tail37000,by decide+kernel⟩
private theorem ne6v:DriftSums 37000 12145 2021404433 5 3001 3668 0x17532e91d1f1874faebdb0 0x809a9879b6704941afe42f78:=
 DriftSums.extend (DriftSums.zero 37000 12145 2021404433 5 3001) 3668 0x17532e91d1f1874faebdb0 0x809a9879b6704941afe42f78 Kq Kq
private theorem ne6w:DriftSums 37000 12145 2021404433 5 3001 3960 0x180571fa746df63a296cb8 0x8af7fa42668914092388891c:=
 DriftSums.extend ne6v 292 0xb24368a27c6eea7aaf08 0xa5d61c8b018cac773a459a4 Kq Kq
private theorem nv2e:DriftSums 37000 12145 2021404433 5 3001 4426 0x18e8b2bc97c11f6b5341d4 0x997888dab576cdc27658770c:=
 DriftSums.extend ne6w 466 0xe340c22353293129d51c 0xe808e984eedb9b952cfedf0 Kq Kq
theorem nmR3:drift 37000 12145 2021404433 75243 5 3001 17 4427=0x1268311766c27393c3f3e529d0:=DriftSums.close nv2e Kq
def b20017:Book:=⟨Grid.na2l,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x1268311766c27393c3f3e529d0,0x3138d24bafc830,0xd848cce0cf7326056786⟩
theorem c20017:b20017.Checked:=⟨naa9,Grid.ngq7.audit,nmR3,tail37000,by decide+kernel⟩
theorem nmR4:drift 37000 12145 2021404433 75243 5 3001 19 3961=0x1143e0e05a8e8f44eb2a5337d4:=DriftSums.close ne6w Kq
def b20019:Book:=⟨Grid.nbA1,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x1143e0e05a8e8f44eb2a5337d4,0x3138d24bafc830,0xf60367f82388884fcb86⟩
theorem c20019:b20019.Checked:=⟨naa9,Grid.ngq8.audit,nmR4,tail37000,by decide+kernel⟩
theorem nmR5:drift 37000 12145 2021404433 80708 5 3001 22 3669=0x11ac434b56624f5b581035de70:=DriftSums.close ne6v Kq
def b20022:Book:=⟨Grid.nbA2,naa8,2013,2021404433,3001,6000,1075,801,0,830,0x11ac434b56624f5b581035de70,0x3138d24bafc830,0x193b1a9d1e6237278db60⟩
theorem c20022:b20022.Checked:=⟨naa9,Grid.ngq9.audit,nmR5,tail37000,by decide+kernel⟩
private theorem ne7X:DriftSums 37000 12145 1930319433 5 6001 3668 0x1639016cab9e416df32630 0x7a62db4b83969de20c4d79b8:=
 DriftSums.extend (DriftSums.zero 37000 12145 1930319433 5 6001) 3668 0x1639016cab9e416df32630 0x7a62db4b83969de20c4d79b8 Kq Kq
private theorem ne7Y:DriftSums 37000 12145 1930319433 5 6001 3960 0x16e22d3ef529702c7412f8 0x8438e5d6f4c32574e03a643c:=
 DriftSums.extend ne7X 292 0xa92bd2498b2ebe80ecc8 0x9d60a8b712c8792d3ecea84 Kq Kq
private theorem nv2v:DriftSums 37000 12145 1930319433 5 6001 4426 0x17b9b4d03a8b3b39af3a34 0x91f9e88aa5ed937535c58cac:=
 DriftSums.extend ne7Y 466 0xd787914561cb0d3b273c 0xdc102b3b12a6e00558b2870 Kq Kq
theorem nmR6:drift 37000 12145 1930319433 75243 5 6001 17 4427=0x118bbafa192251cd9aef599a50:=DriftSums.close nv2v Kq
def b23017:Book:=⟨Grid.nbD3,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x118bbafa192251cd9aef599a50,0x3138d24bafc830,0xaf02e4762124526eb198⟩
theorem c23017:b23017.Checked:=⟨naa9,Grid.ngu3.audit,nmR6,tail37000,by decide+kernel⟩
theorem nmR7:drift 37000 12145 1930319433 75243 5 6001 19 3961=0x1075a659a338fea52d03edd134:=DriftSums.close ne7Y Kq
def b23019:Book:=⟨Grid.nbD4,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x1075a659a338fea52d03edd134,0x3138d24bafc830,0xec7a909e6cf55ab4f380⟩
theorem c23019:b23019.Checked:=⟨naa9,Grid.ngu4.audit,nmR7,tail37000,by decide+kernel⟩
theorem nmR8:drift 37000 12145 1930319433 80708 5 6001 22 3669=0x10d98d0c9aba5efa3e55eabef0:=DriftSums.close ne7X Kq
def b23022:Book:=⟨Grid.nbD5,naa8,2013,1930319433,6001,11000,1075,801,0,919,0x10d98d0c9aba5efa3e55eabef0,0x3138d24bafc830,0x1858fb24fa81c105fad10⟩
theorem c23022:b23022.Checked:=⟨naa9,Grid.ngu5.audit,nmR8,tail37000,by decide+kernel⟩
theorem rows1:Row 1075 1256 801 0 730 1 900 17 24:=
 (Row.extend 18 (Row.single c12017) (Row.extend 21 (Row.single c12019) (Row.single c12022)))
theorem rows901:Row 1075 1256 801 0 770 901 3000 17 24:=
 (Row.extend 18 (Row.single c16617) (Row.extend 21 (Row.single c16619) (Row.single c16622)))
theorem rows3001:Row 1075 1256 801 0 830 3001 6000 17 24:=
 (Row.extend 18 (Row.single c20017) (Row.extend 21 (Row.single c20019) (Row.single c20022)))
theorem rows6001:Row 1075 1256 801 0 919 6001 11000 17 24:=
 (Row.extend 18 (Row.single c23017) (Row.extend 21 (Row.single c23019) (Row.single c23022)))
theorem lookup{a b:ℕ}(ha:0<a)(ha':a≤11000)
  (hb:17≤b)(hb':b≤24):
  ∃r:Book,r.Checked∧r.lo=1075∧r.p.top=1256∧r.simple=801∧r.save=0 ∧
   r.fee=Quintic.Catalog.charge true a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold Quintic.Catalog.charge
 rw[if_neg (show ¬ 80<b by omega)]
 by_cases h:a≤900
 · rw[if_pos h]
   exact rows1 a b ha h hb hb'
 rw[if_neg h]
 by_cases j:a≤3000
 · rw[if_pos j]
   exact rows901 a b (by omega) j hb hb'
 rw[if_neg j]
 by_cases t:a≤6000
 · rw[if_pos t]
   exact rows3001 a b (by omega) t hb hb'
 rw[if_neg t]
 exact rows6001 a b (by omega) ha' hb hb'
noncomputable section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
theorem price
  (hl:1075≤h)(hu:h≤1256)(hm':m≤h)(hm:801≤ m)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:17≤planeB F)(hb':planeB F≤24)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<Quintic.Catalog.charge true (planeA F) (planeB F)*0x5af3107a4000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=lookup ha ha' hb hb'
 have win:b.Window (planeA F) (planeB F) h m:=⟨by omega,by omega,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h):=by
  unfold Book.tangent Book.breadth
  apply lif<;>omega
 rw[←h₄]
 apply Book.label_bound hc win hx hy ha ha' (by omega) on₀ hp hμ hr hs ch agree he hh law graph light
 apply hw.trans
 have hprice:=naR0 hi
 unfold rate
 gcongr
end
end Iris71.Geo.Radial.Quintic.Uniform.Catalog.High17
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Top
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
theorem price
  (hl:1075≤h)(hu:h≤1256)(hm':m≤h)(hm:801≤ m)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(hb':planeB F≤24)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<Quintic.Catalog.charge true (planeA F) (planeB F)*0x5af3107a4000:=by
 by_cases hh:17≤planeB F
 · exact Uniform.Catalog.High17.price hl hu hm' hm hx hy ha ha' hh hb' on₀ hp hμ hr hs ch agree he lif law graph light hw
 by_cases hor:Wide.Orthogonal F H
 · obtain⟨G₀,law₀,data⟩:=hor
   letI:Fact (Irreducible (plane F)):=⟨law₀.irred⟩
   obtain⟨L,T,den,num,cert,hden⟩:=data
   by_cases hh':4≤degreeOf 0 den
   · have hwide:Wide.Orthogonal4 F H:=⟨G₀,law₀,L,T,den,num,cert,hh'⟩
     exact Wide.Catalog.High17.price hwide hl hu hm' hm hx hy ha ha' hb (by omega) on₀ hp hμ hr hs ch agree he lif law graph light hw
   have hthree:Ternary.Wide.Orthogonal F H:=⟨G₀,law₀,L,T,den,num,cert,by omega⟩
   exact Ternary.Wide.Catalog.High17.price hthree hl hu hm' hm hx hy ha ha' hb (by omega) on₀ hp hμ hr hs ch agree he lif law graph light hw
 have bnd:=Wide.Catalog.small_price hor (by omega) hu hx hy ha' (by omega) on₀ hs ch agree he law graph light
 refine lt_of_lt_of_le bnd ?_
 unfold Quintic.Catalog.charge
 split_ifs<;>decide
end Iris71.Geo.Radial.Quintic.Top
end
