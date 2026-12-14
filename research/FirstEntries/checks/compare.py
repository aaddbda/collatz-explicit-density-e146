from pathlib import Path
import re,sys
root=Path(sys.argv[1])/'Level/Descent'
def sig(path,tag):
 s=path.read_text().split(tag,1)[1]
 return re.sub(r'\s+','',s.split(':=',1)[0])
for f,names in [('Base/Entry','first_entry'),('Landings/Landing','fast_landing'),
 ('Landings/Moment','count_minima'),('Landings/Runs','cost_of_escape repeats_of_small_means'),
 ('Landings/Meeting','arrival_count common_point required_band repeats_of_thin_bands'),
 ('Landings/Target','site_mass join_mass'),('Landings/MeetingLaw','meeting_density first_entry_density'),
 ('Results','first_landing meet_above')]:
 for name in names.split():
  tag='theorem '+name
  x=sig(root/(f+'.lean'),tag)
  y=sig(Path('sources/R130/Entry130.lean' if name in ['first_entry','fast_landing'] else 'sources/R130/Transfer130.lean'),tag)
  assert x.replace('4269617743','764137').replace('3746232315','425280')==y,name
  print('Matched',f,name)
for f,t in [('Landings/Moment','def observed'),('Landings/Moment','def totalMin'),('Landings/Meeting','def rim'),('Landings/Target','def Joins'),('Landings/MeetingLaw','def CommonDensity')]:
 def block(p):
  return re.sub(r'\s+','',p.read_text().split(t+' ',1)[1].split('\n\n')[0])
 assert block(root/(f+'.lean'))==block(Path('sources/R130/Transfer130.lean')),t
 print('Matched',f,t)
