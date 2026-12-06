# Reference Python 3 implementation of json_parse_stringify (uses stdlib C _json)
import json

def build_payload(count):
    parts = ['{"service":"ril-bench","version":1,"items":[']
    for i in range(count):
        if i > 0:
            parts.append(",")
        active = "true" if (i & 1) == 0 else "false"
        parts.append(
            f'{{"id":{i},"name":"item_{i}_alpha","score":{i}.5,"active":{active},"tags":["fast","gc","ril_{i}"]}}'
        )
    parts.append("]}")
    return "".join(parts)

def main():
    payload = build_payload(60)
    total_len = 0
    for _ in range(20):
        parsed = json.loads(payload)
        out = json.dumps(parsed, separators=(",", ":"))
        total_len += len(out)
    assert total_len > 100000

if __name__ == "__main__":
    main()
