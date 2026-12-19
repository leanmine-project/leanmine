"""Default paths for labels.py. The pipeline sets each of them through an environment variable."""
import os

LEANMINE = os.environ.get("LEANMINE_ROOT", os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DATA = os.environ.get("LEANMINE_DATA", os.path.join(LEANMINE, "work"))
RESULTS = os.environ.get("LEANMINE_RESULTS", os.path.join(LEANMINE, "out"))
