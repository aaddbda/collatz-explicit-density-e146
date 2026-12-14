import os,signal,subprocess,sys,time
from pathlib import Path
def free():
    return int(next(x.split()[1] for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')))//1024
if free()<10240:raise SystemExit('need 10 GiB available to start')
def abort(*args):raise SystemExit('interrupted')
signal.signal(signal.SIGTERM,abort)
p=subprocess.Popen(['/usr/bin/time','-f','wall=%e RSS_KiB=%M exit=%x','nice','-n','8',*sys.argv[1:]],start_new_session=True)
try:
    while p.poll() is None:
        if free()<3072:raise SystemExit('less than 3 GiB available, stopping this stage')
        time.sleep(1)
    sys.exit(p.returncode)
finally:
    if p.poll() is None:
        os.killpg(p.pid,signal.SIGTERM)
        try:p.wait(timeout=10)
        except subprocess.TimeoutExpired:
            os.killpg(p.pid,signal.SIGKILL)
            p.wait()
