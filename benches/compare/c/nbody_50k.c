// Reference C implementation of nbody_50k (gcc -O3 -lm)
#include <assert.h>
#include <math.h>
#include <stddef.h>

typedef struct {
    double x, y, z;
    double vx, vy, vz;
    double mass;
} Body;

static const double PI = 3.141592653589793;
static const double DAYS_PER_YEAR = 365.24;

static void advance(Body *bodies, size_t n, double dt) {
    for (size_t i = 0; i < n; i++) {
        for (size_t j = i + 1; j < n; j++) {
            double dx = bodies[i].x - bodies[j].x;
            double dy = bodies[i].y - bodies[j].y;
            double dz = bodies[i].z - bodies[j].z;
            double dsq = dx * dx + dy * dy + dz * dz;
            double dist = sqrt(dsq);
            double mag = dt / (dsq * dist);
            double mi = bodies[i].mass;
            double mj = bodies[j].mass;
            bodies[i].vx -= dx * mj * mag;
            bodies[i].vy -= dy * mj * mag;
            bodies[i].vz -= dz * mj * mag;
            bodies[j].vx += dx * mi * mag;
            bodies[j].vy += dy * mi * mag;
            bodies[j].vz += dz * mi * mag;
        }
    }
    for (size_t k = 0; k < n; k++) {
        bodies[k].x += dt * bodies[k].vx;
        bodies[k].y += dt * bodies[k].vy;
        bodies[k].z += dt * bodies[k].vz;
    }
}

static double energy(const Body *bodies, size_t n) {
    double e = 0.0;
    for (size_t i = 0; i < n; i++) {
        e += 0.5 * bodies[i].mass *
             (bodies[i].vx * bodies[i].vx + bodies[i].vy * bodies[i].vy +
              bodies[i].vz * bodies[i].vz);
        for (size_t j = i + 1; j < n; j++) {
            double dx = bodies[i].x - bodies[j].x;
            double dy = bodies[i].y - bodies[j].y;
            double dz = bodies[i].z - bodies[j].z;
            double dist = sqrt(dx * dx + dy * dy + dz * dz);
            e -= (bodies[i].mass * bodies[j].mass) / dist;
        }
    }
    return e;
}

int main(void) {
    double sm = 4.0 * PI * PI;
    Body bodies[5] = {
        {0.0, 0.0, 0.0, 0.0, 0.0, 0.0, sm},
        {4.84143144246472090, -1.16032004402742839, -0.103622044471123109,
         0.00166007664274403694 * DAYS_PER_YEAR,
         0.00769901118419740425 * DAYS_PER_YEAR,
         -0.0000690460016972063023 * DAYS_PER_YEAR,
         0.000954791938424326609 * sm},
        {8.34336671824457987, 4.12479856412430479, -0.403523417114321381,
         -0.00276742510726862411 * DAYS_PER_YEAR,
         0.00499852801234917238 * DAYS_PER_YEAR,
         0.0000230417297573763929 * DAYS_PER_YEAR,
         0.000285885980666130812 * sm},
        {12.8943695621391310, -15.1111514016986312, -0.223307578892655734,
         0.00296460137564761618 * DAYS_PER_YEAR,
         0.00237847173959480950 * DAYS_PER_YEAR,
         -0.0000296589568540237556 * DAYS_PER_YEAR,
         0.0000436624404335156298 * sm},
        {15.3796971148509165, -25.9193146099879641, 0.179258772950371181,
         0.00268067772490389322 * DAYS_PER_YEAR,
         0.00162824170038242295 * DAYS_PER_YEAR,
         -0.0000951592254519715870 * DAYS_PER_YEAR,
         0.0000515138902046611451 * sm},
    };
    double px = 0.0, py = 0.0, pz = 0.0;
    for (size_t i = 0; i < 5; i++) {
        px += bodies[i].vx * bodies[i].mass;
        py += bodies[i].vy * bodies[i].mass;
        pz += bodies[i].vz * bodies[i].mass;
    }
    bodies[0].vx = -px / sm;
    bodies[0].vy = -py / sm;
    bodies[0].vz = -pz / sm;

    double e0 = energy(bodies, 5);
    assert(e0 > -0.169076 && e0 < -0.169074);
    for (int step = 0; step < 50000; step++) {
        advance(bodies, 5, 0.01);
    }
    double e1 = energy(bodies, 5);
    assert(e1 > -0.169079 && e1 < -0.169077);
    return 0;
}
