# Reference Python 3 implementation of regex_match_5k (uses stdlib C _sre)
import re

def main():
    pat = re.compile(r"^[a-zA-Z0-9._-]+@[a-zA-Z0-9-]+\.[a-zA-Z]+$")
    samples = [
        "alice.smith_42@example.com",
        "bob-jones@ril-lang.org",
        "not-an-email-address",
        "user123@sub-domain.io",
        "invalid@@double.net",
    ]
    hits = 0
    for _ in range(1000):
        for s in samples:
            if pat.search(s):
                hits += 1
    assert hits == 3000

if __name__ == "__main__":
    main()
