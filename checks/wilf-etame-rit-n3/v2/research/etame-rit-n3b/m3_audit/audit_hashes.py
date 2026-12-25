#!/usr/bin/env python3
"""Verify every SHA-256 listed in results/etame-rit-n3.md (key files)."""
import hashlib
ROOT='../../../'
expected = {
'research/etame-rit-n3/ritlib.py':'79e2d613906794f40002dc9ad253964499f1d0edb4cfc5d2e66f2625b19ec24d',
'research/etame-rit-n3/verify_partial.py':'828118fbfb9cf57aed543c7e80de18820e64c67869eaf1e91a1b0f7c20c1fa8d',
'research/etame-rit-n3/verify_book.py':'a6af3acb502f428d56015db155bbaab7cceeb3961d6f43872099813e8be59bb4',
'research/etame-rit-n3/verify_rect_books.py':'950ec4ffc4def373ddf2bdedc97a936c2065dbd206d4c5a2fedc2629eafb140a',
'research/etame-rit-n3/verify_walls.py':'27dcbe544fdc3b3212dbfacaeb44a30b664c1c2c6de6dde69dd7a6518b4ab547',
'research/etame-rit-n3/verify_corner_bound.py':'d9d09bb36d408aa557586993b330863d1e7a11d25205ea8e4a8bf1a1780f1c14',
'research/etame-rit-n3/verify_small_rit.py':'fe4ebdcf887192076fdda9cd52bc54b3b421f4080770adffafa291f740f0d275',
'research/etame-rit-n3/data/wild_m20.json':'82d93c703763584b73eecd3d1ac8e268acf68e94da2441d5ec1c7f709c24ff63',
'research/etame-rit-n3/m8_d6/verify_d6.py':'e30e1d534f43fd7172935ab3f366ae71b928cf602fd3d9dfd646ae3307e715be',
'research/etame-rit-n3/m5_cyclic/verify_cyclic.py':'42e267cea18750d57389981ed6f0efc5c3cbc63a05d036402d68be8992dd9069',
'research/etame-rit-n3/m7_formal/lean/RIT3.lean':'2f4815958ae8f4aaf745124dba9d7feb5170c0009d48bbfe6d14cab0dabcd924',
'research/etame-rit-n3/m7_formal/d4_wild_canon.txt':'372f6f53ac98322a6c44ca87a81f70d09fedf47594d32514748e4b1d4fa98e91',
'research/etame-rit-n3/m7_formal/rerun.out':'c96da2d46efc4560fd19925639e257f9ec41ca275985b97459459d4d2fe7f0d4',
'research/etame-rit-n3/m2_e4/rerun_full.out':'b1dc92e05f3fde9b593e9f26161b14c3765d9743432b39e4e6412555cc9f842c',
'research/etame-rit-n3/m3_slice/wild_box444.txt':'a569d4e077c93da8fd5bfda540756525cb092ec51bd6757f66710f679d8c42c0',
'research/etame-rit-n3/m3_slice/wild_d4_canon.txt':'67d8314b441167db301a73d61e8f92e72add015434635f61665ed1db83b6a6f0',
'research/etame-rit-n3/m3_slice/inj_d4_canon.txt':'478f60f8f0ae20b89fec9e9cdeed7e90d18c75ea104f6b1b7926a0230ba306bd',
'research/etame-rit-n3/m4_match/data/wild_D4.txt':'80ebc0ca22c6207f70ca79715d601038eff37381268054de1e655d8ea0a6e98e',
'research/etame-rit-n3/run_all_output.txt':'6ddb43abdba2d825c4d83fa8afde1c144388ac9322f702fa6bc6feec9b01876f',
'research/etame-rit-n3/m5_cyclic/full_check.out':'cd838c5678826a00744e68aee5a907edd6e8d109f17c8f35b69b8dfa5fb646a9',
'research/etame-rit-n3/m5_cyclic/scan_3_3_2.json':'15eae2bbb8197f4cdbed4db7fc39751d1d35531760d641aa07e7af51c2323cdf',
}
for f,h in expected.items():
    actual=hashlib.sha256(open(ROOT+f,'rb').read()).hexdigest()
    assert actual==h, (f,actual,h)
# missing-file finding hashes
missing={
'.ultramath/smy25t8b8/m2/verify_realization_scan.py':'bd0ed1bc35653cf157412198542297085f1c7d60524c740fd2f9c1a4809f3930',
'.ultramath/smy25t8b8/m2/gen_by_size.py':'06db3f9ec77ccd3029d8cfb03140b5b8c49bd30bc05227eb65fef683c58dbbef',
}
for f,h in missing.items():
    actual=hashlib.sha256(open(ROOT+f,'rb').read()).hexdigest()
    assert actual==h, (f,actual,h)
print('ALL LISTED SHA-256 HASHES MATCH (21 key files) + 2 missing-file hashes recorded')
